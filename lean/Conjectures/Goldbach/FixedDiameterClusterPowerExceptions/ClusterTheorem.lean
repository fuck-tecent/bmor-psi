import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Density
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.RemoveWeights
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.ScoreBuild

/-! Ramanujan approximation and two successive positive sieve weights give a power exceptional set. -/

namespace FixedCluster
open Finset Filter
noncomputable section

open scoped Classical

theorem cluster_theorem (grh : PrimeMid.GRH) (m : ℕ) (hm : 2 ≤ m) :
    ∃ H B C d X₀ : ℕ, 0 < H ∧ 0 < B ∧ 0 < C ∧ 2 ≤ d ∧ 16 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X →
        let E := (Icc X (2*X)).filter fun N => Even N ∧ ¬ good m H B X N
        E.card^d ≤ C*X^(d-1) := by
  obtain ⟨k,K,_,hk,hkK,C,hC,hs⟩ := score_pair m
  have hk0 : 0 < k := by omega
  have hK : 2 ≤ K := hk.trans hkK
  have hK0 : 0 < K := by omega
  let U := (2*K).factorial
  let H := U * K
  have hU : 0 < U := Nat.factorial_pos _
  have hH : 0 < H := Nat.mul_pos hU hK0
  have hcost : 1 ≤ cost K := by
    unfold cost
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hK0) (one_le_pow₀ (by norm_num))
  have hc0 : 0 < cost K := lt_of_lt_of_le zero_lt_one hcost
  let δ : ℝ := 1 / (4 * cost K)
  let ε : ℝ := δ^2 / 100000
  let c : ℝ := 1 / (cost K * k)
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := (div_le_iff₀ (by positivity : 0 < 4 * cost K)).mpr (by linarith)
  have hcover : δ * cost K ≤ 1/4 := by
    unfold δ
    exact le_of_eq (by field_simp)
  have he : 0 < ε := by unfold ε; positivity
  have he1 : ε ≤ 1 := by
    unfold ε
    have hz := pow_le_pow_left₀ hd.le hd1 2
    linarith
  have hprec : 33 * ε ≤ δ^2 / 1000 := by
    unfold ε
    linarith [sq_nonneg δ]
  have hc : 0 < c := by unfold c; positivity
  have hval : c * cost K * k = 1 := by
    unfold c
    field_simp
  obtain ⟨B,hB⟩ := range_eventually K hC he he1
  have large : ∀ᶠ X : ℕ in atTop,
      let E := (Icc X (2*X)).filter fun N => Even N ∧ ¬ good m H (B+1+2*K+1) X N
      E.card^1000 ≤ 1*X^(1000-1) := by
    filter_upwards [hB, hs C le_rfl ε he he1, cut_tendsto.eventually (eventually_ge_atTop (H+1)),
      eventually_ge_atTop (100*H), lg_tendsto.eventually (eventually_ge_atTop (30*(H+1))),
      (tendsto_natCast_atTop_atTop.comp lg_tendsto).eventually (eventually_ge_atTop (40/c^2)),
      scale_tendsto.eventually (eventually_ge_atTop (12/δ)), transfer_eventually grh,
      interval_eventually] with X r hscore hD hX hlog hpay hδ harc hI
    have hHX : U*K ≤ X/100 := by change 100*(U*K) ≤ X at hX; omega
    have hcut : U*K < cut X := hD
    have hwh : U*K < wh X := hcut.trans_le le_primorial_self
    have hpay' : 40 ≤ c^2 * (lg X:ℝ) := (div_le_iff₀' (by positivity : 0 < c^2)).mp hpay
    have hp : Pass X K k U B C ε δ :=
      ⟨r, rfl, hHX, hwh, hk0, hkK, hd, hd1, hcover, hprec, (div_le_iff₀' hd).mp hδ, harc, hI⟩
    obtain ⟨⟨q⟩, hright⟩ := hscore U hU hcut.le (PrimeMid.radius X) (wh_le_radius r.hx1)
    refine density_finish (B := B+1) hK hm rfl rfl r.hx1 hHX r.hs hlog ?_
    intro a ha _ E _ hE hz hmod b hb
    exact hp.count ha hb hE hz hmod (show 1 ≤ m by omega) hc hval hpay' q hright
  obtain ⟨X₀,h₀⟩ := eventually_atTop.1 large
  exact ⟨H,B+1+2*K+1,1,1000,max 16 X₀,hH,by omega,by decide,by decide,
    le_max_left _ _,fun X hX => h₀ X ((le_max_right _ _).trans hX)⟩

end
end FixedCluster
