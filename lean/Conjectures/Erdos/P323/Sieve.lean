import Mathlib
import Conjectures.Erdos.P323.Scale
import Conjectures.Erdos.P323.PrimeBoxes
/-
Erdős 323. Peilin Liu and OpenAI Dot, adapted for Goldbach and v4.36.0.
https://github.com/peilinliu66-dev/number-theory-notes/tree/4806cba98f15e64781335a06422da12e14761411/Erdos323
Arithmetic Jacobian results by OpenAI Math, with community ports on Goldbach.
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
Count and statement copyright 2025–2026 The Formal Conjectures Authors.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Changes include grouping files, expanding local abbreviations, making instances
explicit, updating proofs, and identifying the two counting functions.
-/
-- ShortFlagSieve
section
noncomputable section
open Finset Filter
open scoped Classical
namespace JSP269.ShortFlag

theorem keep_half {α : Type*} [DecidableEq α] {S R : Finset α} {U V h K Y A : ℝ}
    (sub : R ⊆ S) (hV : 0 ≤ V) (hh : 0 < h) (hU : 0 < U)
    (hK : 2*K/h ≤ U) (mass : h*V ≤ (S.card:ℝ))
    (bad : (R.card:ℝ)*U ≤ K*V) (hA : 0 ≤ A) (hY : Y ≤ A*V) :
    Y ≤ (2*A/h)*((S \ R).card:ℝ) := by
  have cost : 2*(R.card:ℝ) ≤ h*V := by
    apply le_of_mul_le_mul_right _ hU
    calc
      _ = 2*((R.card:ℝ)*U) := by ring
      _ ≤ 2*(K*V) := mul_le_mul_of_nonneg_left bad (by norm_num)
      _ = (2*K)*V := by ring
      _ ≤ (U*h)*V := mul_le_mul_of_nonneg_right ((div_le_iff₀ hh).mp hK) hV
      _ = _ := by ring
  have hc : ((S \ R).card:ℝ) + R.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card sub
  have enough : h*V ≤ 2*((S \ R).card:ℝ) := by linarith
  refine hY.trans ?_
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hh).mpr
  calc
    _ = A*(h*V) := by ring
    _ ≤ A*(2*((S \ R).card:ℝ)) := mul_le_mul_of_nonneg_left enough hA
    _ = _ := by ring

theorem eventually_base (q : ℕ) (M : ℝ) :
    ∀ᶠ P : ℕ in atTop, ∀ J : ℕ, P < 16^q * 16^(q*J) → M < Scale.base J := by
  have ev : ∀ᶠ P : ℕ in atTop, (16:ℝ)^q * M^q < (P:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [ev] with P hp
  intro J hJ
  by_contra! h
  have hpos : 0 ≤ Scale.base J := by unfold Scale.base; positivity
  have hh : (P:ℝ) < (16:ℝ)^q * (Scale.base J)^q := by
    rw [← Scale.cast_pow]
    exact_mod_cast hJ
  exact hp.not_ge (hh.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos h _) (by positivity)))

end JSP269.ShortFlag

namespace JSP269
open PrimeBoxesDot ShortFlag

set_option maxHeartbeats 800000 in
theorem sieve323 : SieveSpec := by
  intro m k hm hk η hη hcrit
  obtain ⟨c⟩ := scales hm hk hη hcrit
  obtain ⟨c₀,hc₀,he⟩ := prime_subset_of_every_P c.lo c.hi
    (fun i => c.ha.trans (c.lo_lb i)) (fun i => Nat.lt_succ_self _) c.windows
  let z := min c₀ 1
  have hz : 0 < z := lt_min hc₀ zero_lt_one
  have hzm : 0 < z^m := by positivity
  let K := (m:ℝ)*(m+1)*(c.L+1)*(↑(3*c.q : ℕ):ℝ)
  let A := ((16:ℝ)^c.q)^m
  have hA : 0 < A := by unfold A; positivity
  have hq : 0 < (c.q:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt c.hq
  let i₀ : Fin m := ⟨0,by omega⟩
  refine ⟨1/(2*(c.q:ℝ)),2*A/z^m,by positivity,by positivity,?_⟩
  filter_upwards [he,eventually_base c.q (m.factorial:ℝ),eventually_base c.q (2*K/z^m)]
    with P hp hf hd
  obtain ⟨J,hJ,hlo,hhi,hmass⟩ := hp
  have hD := Scale.base_gt hJ
  have hU : 1 < ((16^(c.a*J):ℕ):ℝ) := by
    rw [Scale.cast_pow]
    exact one_lt_pow₀ hD (show c.a ≠ 0 from Nat.ne_of_gt c.ha)
  have hT : 1 ≤ ((16^(c.b*J):ℕ):ℝ) := by
    rw [Scale.cast_pow]
    exact one_le_pow₀ hD.le
  let B := c.side i₀ J
  have hB : ∀ i, 1 ≤ B i := fun i => c.side_pos i₀ i J
  have hlower : z * ((16^(c.q*J):ℕ):ℝ) ≤
      ((represented (16^(c.q*J)) (powerWindows c.lo c.hi J)).card : ℝ) :=
    (mul_le_mul (min_le_left c₀ 1) (Nat.cast_le.mpr hlo)
      (Nat.cast_nonneg _) hc₀.le).trans hmass
  obtain ⟨S,p,hs,hS,hp,hsep⟩ := mixed_box_with_factors i₀ B c.lo c.hi
    (c.side_long i₀ J) c.lo_lb c.hi_ub c.sep hz (min_le_right _ _) hlower
  let R := S.filter (Bad (k-1) B (Scale.base J))
  have hbad : (R.card:ℝ) * ((16^(c.a*J):ℕ):ℝ) ≤ K*(∏ i, (B i:ℝ)) :=
    ShortFlag.count i₀ p hB hD.le hT hU hS hp hsep
      (c.det_growth i₀ hJ (hf J hhi)) (c.avoid_growth i₀ hJ)
  have high : 2*K/z^m ≤ ((16^(c.a*J):ℕ):ℝ) := by
    rw [Scale.cast_pow]
    exact (hd J hhi).le.trans (by simpa using pow_le_pow_right₀ hD.le c.ha)
  refine ⟨B,S \ R,fun i => ⟨hB i, (c.side_le i₀ i J).trans hlo⟩,
    keep_half (filter_subset _ S) (by positivity) hzm (zero_lt_one.trans hU) high hs hbad hA.le
      (c.retained_volume i₀ hJ hη hlo hhi),?_⟩
  intro x hx
  obtain ⟨hxs,hn⟩ := mem_sdiff.mp hx
  refine ⟨hS x hxs,?_⟩
  intro v he hv
  by_contra hne
  apply hn
  exact mem_filter.mpr ⟨hxs,v,hne,he,fun u => (hv u).trans
    (mul_le_mul_of_nonneg_left (c.radius hJ hhi) (Nat.cast_nonneg _))⟩

end JSP269
end
end

