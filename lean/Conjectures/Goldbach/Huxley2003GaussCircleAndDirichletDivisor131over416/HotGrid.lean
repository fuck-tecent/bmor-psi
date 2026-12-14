import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.SparseMoment

/-!
Sub1. Pointwise grid transfer for the exact Huxley 131/416 target.
Requires SparseMoment and its unmodified staged inputs.
The independent marker uses only joint frequency energies. A block of length
floor(X^(131/416)) is selected iff every point is hot, with a collar on both
sides of [X,2X]; its only representative is the left endpoint. Both signed
error propagations account for the full logarithmic divisor drift.
The O(X^(177/416) log^2(4X)) count is for checks, NOT all exceptional points.
The equivalence is unconditional; HotGridControl itself is NOT asserted.
-/

/- HotSet -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def hot (X : ℕ) : Finset ℕ :=
  (Icc 1 (4*X)).filter fun N => (X:ℝ)^((131:ℝ)/208) < 2*jointEnergy (4*X) N

theorem cold_bound {X N : ℕ} (hN : 2 ≤ N) (hlo : X ≤ 2*N) (hhi : N ≤ 4*X)
    (hc : N ∉ hot X) : bothErrors N ≤ threshold N := by
  have hX : (X:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hlo
  have hw : 2*jointEnergy (4*X) N ≤ (X:ℝ)^((131:ℝ)/208) :=
    le_of_not_gt fun h => hc (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hhi⟩,h⟩)
  have hp : (2:ℝ)^((131:ℝ)/208) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (131:ℝ)/208 ≤ 1)
  have hu : (N:ℝ)^((131:ℝ)/208) = (U N)^2 := by
    unfold U
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul (by positivity)]
    norm_num
  apply joint_safe hN hhi
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  calc
    _ ≤ _ := hw
    _ ≤ (2*(N:ℝ))^((131:ℝ)/208) := Real.rpow_le_rpow (by positivity) hX (by norm_num)
    _ = (2:ℝ)^((131:ℝ)/208) * (U N)^2 := by
      rw [Real.mul_rpow (by norm_num) (by positivity),hu]
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (sq_nonneg _)

theorem hot_count {X : ℕ} (hX : 2 ≤ X) :
    ((hot X).card:ℝ) ≤ 1920*(X:ℝ)^((77:ℝ)/104)*(1+Real.log (4*(X:ℝ)))^2 := by
  have hx0 : (0:ℝ) < X := by positivity
  have hsub : hot X ⊆ Icc 1 (4*X) := filter_subset _ _
  have he : (X:ℝ)^((77:ℝ)/104) * (X:ℝ)^((131:ℝ)/208) =
      (X:ℝ) * (X:ℝ)^((77:ℝ)/208) := by
    conv_rhs => lhs; rw [← Real.rpow_one (X:ℝ)]
    rw [← Real.rpow_add hx0,← Real.rpow_add hx0]
    norm_num
  have hscale : (scale (4*X):ℝ) ≤ 8*(X:ℝ)^((77:ℝ)/208) := by
    refine (scale_bounds hX (show X ≤ 4*X by omega)).2.2.trans ?_
    have hp : (4:ℝ)^((77:ℝ)/208) ≤ 4 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ) ≤ 4) (by norm_num : (77:ℝ)/208 ≤ 1)
    push_cast
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp
      (by positivity : 0 ≤ (X:ℝ)^((77:ℝ)/208))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (X:ℝ)^((131:ℝ)/208))
  calc
    _ = ∑ _N ∈ hot X, (X:ℝ)^((131:ℝ)/208) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ N ∈ hot X, 2*jointEnergy (4*X) N :=
      sum_le_sum fun _ h => (mem_filter.mp h).2.le
    _ ≤ ∑ N ∈ Icc 1 (4*X), 2*jointEnergy (4*X) N :=
      sum_le_sum_of_subset_of_nonneg hsub (fun N _ _ =>
        mul_nonneg (by norm_num) (jointEnergy_nonneg _ N))
    _ ≤ 2*(30*((4*X:ℕ):ℝ)*(scale (4*X):ℝ)*(1+Real.log ((4*X:ℕ):ℝ))^2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (jointEnergy_mean (by omega)) (by norm_num)
    _ ≤ 2*(30*(4*(X:ℝ))*(8 * (X:ℝ)^((77:ℝ)/208))*(1+Real.log (4*(X:ℝ)))^2) := by
      push_cast; gcongr
    _ = 1920*((X:ℝ)*(X:ℝ)^((77:ℝ)/208))*(1+Real.log (4*(X:ℝ)))^2 := by ring
    _ = _ := by rw [← he];ring

def mesh (X : ℕ) := ⌊U X⌋₊

theorem mesh_bounds {X : ℕ} (hX : 16 ≤ X) :
    1 ≤ mesh X ∧ 4*mesh X ≤ X ∧ (mesh X:ℝ) ≤ U X ∧ U X ≤ 2*(mesh X:ℝ) := by
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hu : 1 ≤ U X := Real.one_le_rpow hx (by norm_num)
  have h1 : 1 ≤ mesh X := Nat.le_floor (by simpa using hu)
  have h1' : (1:ℝ) ≤ mesh X := by exact_mod_cast h1
  have hm : (mesh X:ℝ) ≤ U X := Nat.floor_le (by linarith)
  have hu' : U X < (mesh X:ℝ) + 1 := Nat.lt_floor_add_one _
  have hs : (mesh X:ℝ) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact hm.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  have hs' : (mesh X)^2 ≤ X := by
    have h := pow_le_pow_left₀ (by positivity) hs 2
    rw [Real.sq_sqrt (by positivity)] at h
    exact_mod_cast h
  refine ⟨h1,?_,hm,by linarith⟩
  by_cases h : 4 ≤ mesh X
  · exact (Nat.mul_le_mul_right (mesh X) h).trans (by simpa only [sq] using hs')
  · omega

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- Brackets -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


/-- j indicates the single sample point j * mesh X, used *only* if its entire
    block is above the independent frequency-energy threshold. -/
def checkpoints (X : ℕ) : Finset ℕ :=
  (Icc 1 (4*X)).filter fun j => ∀ r ∈ range (mesh X), j*mesh X+r ∈ hot X

theorem occupied_card (X : ℕ) :
    (checkpoints X).card * mesh X ≤ (hot X).card := by
  let H := mesh X
  have h : ((checkpoints X) ×ˢ (range H)).card ≤ (hot X).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.1*H+p.2)
    · intro p hp
      obtain ⟨hj,hr⟩ := mem_product.mp hp
      exact (mem_filter.mp hj).2 p.2 hr
    · rintro ⟨j,r⟩ h1 ⟨k,t⟩ h2 he
      have hr : r < H := mem_range.mp (mem_product.mp h1).2
      have ht : t < H := mem_range.mp (mem_product.mp h2).2
      change j*H+r = k*H+t at he
      rcases lt_trichotomy j k with h|h|h
      · have hm := Nat.mul_le_mul_right H (show j+1 ≤ k by omega)
        rw [Nat.add_mul,one_mul] at hm
        omega
      · subst k
        have : r = t := by omega
        rw [this]
      · have hm := Nat.mul_le_mul_right H (show k+1 ≤ j by omega)
        rw [Nat.add_mul,one_mul] at hm
        omega
  simpa only [card_product,card_range] using h

theorem checkpoint_count {X : ℕ} (hX : 16 ≤ X) :
    ((checkpoints X).card:ℝ) ≤
      3840*(X:ℝ)^((177:ℝ)/416)*(1+Real.log (4*(X:ℝ)))^2 := by
  have hx0 : (0:ℝ) < X := by positivity
  have hu : 0 < U X := by unfold U; positivity
  have hm := (mesh_bounds hX).2.2.2
  have hc : ((checkpoints X).card:ℝ)*(mesh X:ℝ) ≤ (hot X).card := by
    exact_mod_cast occupied_card X
  have he : (X:ℝ)^((177:ℝ)/416) * U X = (X:ℝ)^((77:ℝ)/104) := by
    unfold U
    rw [← Real.rpow_add hx0]
    norm_num
  refine le_of_mul_le_mul_right ?_ hu
  calc
    _ ≤ ((checkpoints X).card:ℝ)*(2*(mesh X:ℝ)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = 2*(((checkpoints X).card:ℝ)*(mesh X:ℝ)) := by ring
    _ ≤ 2*(1920*(X:ℝ)^((77:ℝ)/104)*(1+Real.log (4*(X:ℝ)))^2) :=
      mul_le_mul_of_nonneg_left (hc.trans (hot_count (by omega))) (by norm_num)
    _ = _ := by rw [← he];ring

/-- Every eligible block supplies either a cold point, or the predetermined
    left endpoint when all points in the block are hot. -/
theorem sample_exists {X j : ℕ} (hX : 16 ≤ X) (hj : 1 ≤ j) (hj' : j ≤ 4*X) :
    ∃ r ∈ range (mesh X), (j*mesh X + r ∉ hot X) ∨ (r = 0 ∧ j ∈ checkpoints X) := by
  by_cases h : j ∈ checkpoints X
  · exact ⟨0,mem_range.mpr (mesh_bounds hX).1,Or.inr ⟨rfl,h⟩⟩
  by_contra! he
  exact h (mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,hj'⟩,fun r hr => (he r hr).1⟩)

def sampledAt (X M : ℕ) : Prop := M ∉ hot X ∨ ∃ j ∈ checkpoints X, M = j * mesh X

theorem sample_bracket {X N : ℕ} (hX : 16 ≤ X) (hlo : X ≤ N) (hhi : N ≤ 2*X) :
    ∃ a b : ℕ, (2 ≤ a ∧ X ≤ 2*a ∧ a ≤ N ∧ N ≤ a+2*mesh X ∧ sampledAt X a) ∧
      (N ≤ b ∧ b ≤ 4*X ∧ b ≤ N+2*mesh X ∧ sampledAt X b) := by
  let H := mesh X
  let q := N / H
  have h1 : 1 ≤ H := (mesh_bounds hX).1
  have h4 : 4*H ≤ X := (mesh_bounds hX).2.1
  have hq : 4 ≤ q := (Nat.le_div_iff_mul_le h1).mpr (h4.trans hlo)
  have hq' : q ≤ N := Nat.div_le_self _ _
  have hm : q*H ≤ N := Nat.div_mul_le_self _ _
  have hn : N < q*H + H := by
    have h := Nat.mod_add_div N H
    rw [Nat.mul_comm H] at h
    have hd : N % H < H := Nat.mod_lt _ h1
    unfold q;omega
  obtain ⟨r,hr,ha⟩ := sample_exists hX (show 1 ≤ q-1 by omega) (by omega)
  obtain ⟨t,ht,hb⟩ := sample_exists hX (show 1 ≤ q+1 by omega) (by omega)
  have hr' : r < H := mem_range.mp hr
  have ht' : t < H := mem_range.mp ht
  have hand : (q-1)*H + H = q*H := by rw [← Nat.succ_mul,show (q-1).succ = q by omega]
  have hpost : (q+1)*H = q*H+H := Nat.succ_mul _ _
  refine ⟨(q-1)*H+r,(q+1)*H+t,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · omega
  · omega
  · omega
  · change N ≤ (q-1)*H+r+2*H; omega
  · rcases ha with ha|⟨rfl,hj⟩
    · exact Or.inl ha
    · exact Or.inr ⟨q-1,hj,rfl⟩
  · omega
  · omega
  · change (q+1)*H+t ≤ N+2*H; omega
  · rcases hb with hb|⟨rfl,hj⟩
    · exact Or.inl hb
    · exact Or.inr ⟨q+1,hj,rfl⟩

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- Propagation -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


theorem lattice_monotone : Monotone latticeCount := by
  intro a b hab
  rw [latticeCount_eq,latticeCount_eq]
  unfold gaussCircleCount
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  exact mem_gaussCircleFinset.mpr ((mem_gaussCircleFinset.mp hp).trans (Nat.cast_le.mpr hab))

theorem divisor_monotone : Monotone divisorSum := by
  intro a b hab
  unfold divisorSum
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hab) (fun _ _ _ => by positivity)

theorem circle_one_sided {a b : ℕ} (hab : a ≤ b) :
    circleError a ≤ circleError b + Real.pi*((b:ℝ)-a) := by
  unfold circleError
  linarith only [lattice_monotone hab]

theorem divisor_one_sided {a b : ℕ} (γ : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    divisorError γ a ≤ divisorError γ b + ((b:ℝ)-a)*(Real.log b+1+|2*γ-1|) := by
  have ha0 : (0:ℝ) < a := by positivity
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hb0 : (0:ℝ) < b := by linarith
  have hlog : (a:ℝ)*(Real.log b - Real.log a) ≤ (b:ℝ)-a := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (div_pos hb0 ha0)) ha0.le).trans_eq ?_
    rw [mul_sub,mul_div_cancel₀ _ ha0.ne',mul_one]
  have hgam := mul_le_mul_of_nonneg_left (le_abs_self (2*γ-1)) (sub_nonneg.mpr hab')
  unfold divisorError
  linarith only [hlog,hgam,divisor_monotone hab]

def drift (X : ℕ) : ℝ := 2*U X*(4+|2*Real.eulerMascheroniConstant-1|+Real.log (4*(X:ℝ)))

theorem short_drift {a b X : ℕ} (hX : 16 ≤ X) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 4*X)
    (hd : b ≤ a + 2*mesh X) :
    circleError a ≤ circleError b + drift X ∧
    divisorError Real.eulerMascheroniConstant a ≤ divisorError Real.eulerMascheroniConstant b + drift X := by
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hb4 : (b:ℝ) ≤ 4*(X:ℝ) := by exact_mod_cast hb
  have hl := Real.log_nonneg (hb1.trans hb4)
  have hlb := Real.log_nonneg hb1
  have hlg := Real.log_le_log (by linarith : (0:ℝ) < b) hb4
  have hu : 0 ≤ U X := by unfold U; positivity
  have hdelta0 : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hab)
  have hdelta : (b:ℝ)-a ≤ 2*U X := by
    have h1 : (b:ℝ) ≤ a + 2*(mesh X:ℝ) := by exact_mod_cast hd
    linarith only [h1,(mesh_bounds hX).2.2.1]
  let g := 2*Real.eulerMascheroniConstant-1
  have hg : 0 ≤ |g| := abs_nonneg _
  have hpi : Real.pi ≤ 4+|g|+Real.log (4*(X:ℝ)) := by linarith [Real.pi_le_four]
  have hdd : Real.log b + 1 + |g| ≤ 4+|g|+Real.log (4*(X:ℝ)) := by linarith
  constructor
  · apply (circle_one_sided hab).trans
    apply add_le_add le_rfl
    rw [mul_comm Real.pi]
    exact mul_le_mul hdelta hpi Real.pi_pos.le (by positivity)
  · apply (divisor_one_sided _ (by omega) hab).trans
    apply add_le_add le_rfl
    exact mul_le_mul hdelta hdd (by positivity) (by positivity)

/-- Negative excursions propagate to the left, positive excursions to the right.
    The two main terms have distinct drifts; the uniform one is sufficient. -/
theorem interpolate {a b X N : ℕ} {B : ℝ} (hX : 16 ≤ X)
    (ha : 2 ≤ a) (haN : a ≤ N) (hNb : N ≤ b) (hb : b ≤ 4*X)
    (hd1 : N ≤ a+2*mesh X) (hd2 : b ≤ N+2*mesh X)
    (hA : bothErrors a ≤ B) (hB : bothErrors b ≤ B) :
    bothErrors N ≤ B + drift X := by
  obtain ⟨hca,hda⟩ := short_drift hX ha haN (hNb.trans hb) hd1
  obtain ⟨hcb,hdb⟩ := short_drift hX (ha.trans haN) hNb hb hd2
  obtain ⟨hca',hda'⟩ := max_le_iff.mp hA
  obtain ⟨hcb',hdb'⟩ := max_le_iff.mp hB
  apply max_le
  · exact abs_le.mpr ⟨by linarith only [hca,(abs_le.mp hca').1],
      by linarith only [hcb,(abs_le.mp hcb').2]⟩
  · exact abs_le.mpr ⟨by linarith only [hda,(abs_le.mp hda').1],
      by linarith only [hdb,(abs_le.mp hdb').2]⟩

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- HotGridMax -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


theorem threshold_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : threshold m ≤ threshold n := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hf := F₂_pos
  have hlg := Real.log_nonneg hm1
  have hu : U m ≤ U n := Real.rpow_le_rpow (by positivity) hmn' (by norm_num)
  have hl := Real.log_le_log (by linarith : (0:ℝ) < m) hmn'
  have hn : 0 ≤ U n := by unfold U;positivity
  unfold threshold
  exact mul_le_mul (mul_le_mul_of_nonneg_left hu hf.le)
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hl) 3) (by positivity) (by positivity)

theorem drift_le_threshold {X : ℕ} (hX : 16 ≤ X) : drift X ≤ threshold (4*X) := by
  have hx : (1:ℝ) ≤ 4*(X:ℝ) := by exact_mod_cast (show 1 ≤ 4*X by omega)
  have hlg := Real.log_nonneg hx
  have hpow : (1+Real.log (4*(X:ℝ))) ≤ (1+Real.log (4*(X:ℝ)))^3 :=
    le_self_pow₀ (by linarith) (by decide)
  have hg : |2*Real.eulerMascheroniConstant-1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Real.one_half_lt_eulerMascheroniConstant],
      by linarith [Real.eulerMascheroniConstant_lt_two_thirds]⟩
  have hf : 10 ≤ F₂ := by unfold F₂;linarith [F₁_pos]
  have hu : U X ≤ U (4*X) := Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast (show X ≤ 4*X by omega)) (by norm_num)
  have hu0 : 0 ≤ U X := by unfold U;positivity
  have hu1 : 0 ≤ U (4*X) := hu0.trans hu
  unfold drift threshold
  calc
    _ ≤ 2*U X*(5*(1+Real.log (4*(X:ℝ)))^3) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hg,hlg,hpow]
    _ = 10*U X*(1+Real.log (4*(X:ℝ)))^3 := by ring
    _ ≤ _ := by
      have h4 : ((4*X:ℕ):ℝ) = 4*(X:ℝ) := by push_cast; rfl
      rw [h4]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hf hu hu0 F₂_pos.le) (by positivity)

/-- Only indices j in these independent frequency-selected checks are retained.
    Each contributes exactly its left endpoint j * mesh X. -/
def hotGrid (X : ℕ) : Finset ℕ :=
  (checkpoints X).filter fun j => X ≤ 2*(j*mesh X) ∧ j*mesh X ≤ 4*X

theorem grid_count {X : ℕ} (hX : 16 ≤ X) :
    ((hotGrid X).card:ℝ) ≤ 3840*(X:ℝ)^((177:ℝ)/416)*(1+Real.log (4*(X:ℝ)))^2 :=
  (Nat.cast_le.mpr (card_le_card (show hotGrid X ⊆ checkpoints X from filter_subset _ _))).trans
    (checkpoint_count hX)

theorem grid_sample_bound {X M : ℕ} {B : ℝ}
    (hM : 2 ≤ M) (hlo : X ≤ 2*M) (hhi : M ≤ 4*X)
    (h : ∀ j ∈ hotGrid X, bothErrors (j*mesh X) ≤ B)
    (hs : sampledAt X M) : bothErrors M ≤ max B (threshold (4*X)) := by
  rcases hs with hc|⟨j,hj,rfl⟩
  · exact ((cold_bound hM hlo hhi hc).trans (threshold_mono (by omega) hhi)).trans (le_max_right _ _)
  · exact (h j (mem_filter.mpr ⟨hj,hlo,hhi⟩)).trans (le_max_left _ _)

/-- A pointwise maximum inequality, not a density conclusion. Both signs and
    both dyadic boundaries are covered by the adjacent blocks. -/
theorem grid_max {X N : ℕ} {B : ℝ}
    (hX : 16 ≤ X) (hlo : X ≤ N) (hhi : N ≤ 2*X)
    (h : ∀ j ∈ hotGrid X, bothErrors (j*mesh X) ≤ B) :
    bothErrors N ≤ max B (threshold (4*X)) + threshold (4*X) := by
  obtain ⟨a,b,⟨ha,hXa,haN,hda,hsa⟩,⟨hNb,hbX,hdb,hsb⟩⟩ := sample_bracket hX hlo hhi
  have hA := grid_sample_bound ha hXa (by omega : a ≤ 4*X) h hsa
  have hB := grid_sample_bound (by omega : 2 ≤ b) (by omega : X ≤ 2*b) hbX h hsb
  exact (interpolate hX ha haN hNb hbX hda hdb hA hB).trans
    (add_le_add le_rfl (drift_le_threshold hX))

/-- Any larger deviation forces a large deviation at a specific hotGrid location. -/
theorem grid_witness {X N : ℕ} {B : ℝ}
    (hX : 16 ≤ X) (hlo : X ≤ N) (hhi : N ≤ 2*X)
    (hbad : max B (threshold (4*X)) + threshold (4*X) < bothErrors N) :
    ∃ j ∈ hotGrid X, B < bothErrors (j*mesh X) := by
  by_contra! h
  exact hbad.not_ge (grid_max hX hlo hhi h)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- DyadicHot -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


/-- A genuine pointwise obligation, limited to a frequency-defined sparse set.
    No hypothesis involving the unknown errors occurs in the selection rule. -/
def HotGridControl : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 23/1248 → ∃ C : ℝ, 0 < C ∧
    ∀ k X : ℕ, X = 2^k → 16 ≤ X → ∀ j ∈ hotGrid X,
      bothErrors (j*mesh X) ≤ C*((j*mesh X:ℕ):ℝ)^(((131:ℝ)/416)+ε)

theorem hotGridControl_of_frozen (h : Frozen) : HotGridControl := by
  obtain ⟨γ,hγ,hf⟩ := frozen_iff.mp h
  have hg : γ = Real.eulerMascheroniConstant :=
    tendsto_nhds_unique hγ harmonic_sub_log_tendsto
  subst γ
  intro ε he _
  obtain ⟨C,hC,h⟩ := hf ε he
  refine ⟨C,hC,fun _ X _ hX j hj => ?_⟩
  have hlo := (mem_filter.mp hj).2.1
  exact max_le_iff.mpr (h (j*mesh X) (by omega))

theorem endpoints_to_dyadic {ε C D : ℝ} (he : 0 < ε) (hC : 0 < C) (hD : 0 < D)
    (hd : ∀ M : ℕ, 2 ≤ M → threshold M ≤ D*(M:ℝ)^(((131:ℝ)/416)+ε))
    {X N : ℕ} (hX : 16 ≤ X) (hlo : X ≤ N) (hhi : N ≤ 2*X)
    (hc : ∀ j ∈ hotGrid X,
      bothErrors (j*mesh X) ≤ C*((j*mesh X:ℕ):ℝ)^(((131:ℝ)/416)+ε)) :
    bothErrors N ≤ ((C+2*D)*(4:ℝ)^(((131:ℝ)/416)+ε))*(N:ℝ)^(((131:ℝ)/416)+ε) := by
  let e : ℝ := 131/416+ε
  have he' : 0 < e := by unfold e; positivity
  let P := ((4*X:ℕ):ℝ)^e
  have hp : 0 ≤ P := by unfold P; positivity
  have hc' : ∀ j ∈ hotGrid X, bothErrors (j*mesh X) ≤ C*P := by
    intro j hj
    have hle : j*mesh X ≤ 4*X := (mem_filter.mp hj).2.2
    exact (hc j hj).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) he'.le) hC.le)
  have hd' : threshold (4*X) ≤ D*P := hd _ (by omega)
  have hp' : P ≤ (4*(N:ℝ))^e := by
    unfold P
    apply Real.rpow_le_rpow (by positivity) _ he'.le
    exact_mod_cast (show 4*X ≤ 4*N by omega)
  have hmax : max (C*P) (threshold (4*X)) ≤ (C+D)*P := by
    apply max_le
    · linarith only [mul_nonneg hD.le hp]
    · linarith only [hd',mul_nonneg hC.le hp]
  calc
    _ ≤ max (C*P) (threshold (4*X)) + threshold (4*X) := grid_max hX hlo hhi hc'
    _ ≤ (C+2*D)*P := by linarith only [hmax,hd']
    _ ≤ (C+2*D)*(4*(N:ℝ))^e := mul_le_mul_of_nonneg_left hp' (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity),← mul_assoc]

theorem frozen_of_hotGridControl (h : HotGridControl) : Frozen := by
  refine frozen_iff.mpr ⟨Real.eulerMascheroniConstant,harmonic_sub_log_tendsto,fun ε he => ?_⟩
  by_cases hw : 23/1248 < ε
  · obtain ⟨C,hC,hf⟩ := total_of_wide_epsilon hw
    exact ⟨C,hC,fun N hN => max_le_iff.mp (hf N hN)⟩
  obtain ⟨C,hC,hc⟩ := h ε he (le_of_not_gt hw)
  obtain ⟨D,hD,hd⟩ := threshold_le_eps he
  let e : ℝ := 131/416+ε
  let A := (C+2*D)*(4:ℝ)^e
  let B := ∑ n ∈ range 32, bothErrors n
  have ha : 0 < A := by unfold A; positivity
  have hnn : ∀ n : ℕ, 0 ≤ bothErrors n := fun n =>
      (abs_nonneg _).trans (le_max_left _ _)
  have hb : 0 ≤ B := sum_nonneg fun n _ => hnn n
  refine ⟨max A B,ha.trans_le (le_max_left _ _),fun N hN => max_le_iff.mp ?_⟩
  change bothErrors N ≤ max A B * (N:ℝ)^e
  by_cases hn : 32 ≤ N
  · let k := Nat.log 2 N
    let X := 2^k
    have hlo : X ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hhi : N ≤ 2*X := by
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
      rw [pow_succ,Nat.mul_comm] at hlt
      exact hlt.le
    have hX : 16 ≤ X := by omega
    exact (endpoints_to_dyadic he hC hD hd hX hlo hhi (hc k X rfl hX)).trans
      (mul_le_mul_of_nonneg_right (le_max_left A B) (by positivity))
  · have hB : bothErrors N ≤ B :=
      single_le_sum (f := bothErrors) (fun n _ => hnn n) (mem_range.mpr (by omega : N < 32))
    have hp : 1 ≤ (N:ℝ)^e := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega))
      (by unfold e; positivity)
    exact (hB.trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right (hb.trans (le_max_right _ _)) hp)

theorem frozen_iff_hotGridControl : Frozen ↔ HotGridControl :=
  ⟨hotGridControl_of_frozen,frozen_of_hotGridControl⟩

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
