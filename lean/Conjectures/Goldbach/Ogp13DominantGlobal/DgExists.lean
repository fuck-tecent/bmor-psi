import Conjectures.Goldbach.Ogp13DominantGlobal.DgGate
import Conjectures.Goldbach.Ogp13DominantGlobal.DgNormal
import Conjectures.Goldbach.Ogp13DominantGlobal.DgPoly

namespace DG
open OG Filter

private theorem choose_size {K m t : ℕ} {ρ : ℝ} {a : Fin m → ℂ}
    {b : Fin t → Polynomial ℂ} {y : Fin t → ℂ} (low : ℕ)
    (ha : ∀ i, a i ≠ 0) (hy : ∀ i, ‖y i‖ < ρ) :
    ∃ n : ℕ, 4 ≤ n ∧ low ≤ n ∧ (∀ i, 1 ≤ (n:ℝ) * ‖a i‖) ∧
      ∀ i, (n:ℝ) * ‖y i‖ < ((n-2:ℕ):ℝ) * ρ ∧
        ∀ j : Fin K, ‖(b i).coeff j.val‖ < (n:ℝ) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha' : ∀ᶠ n : ℕ in atTop, ∀ i, 1 ≤ (n:ℝ) * ‖a i‖ := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [hn.eventually (eventually_ge_atTop (1 / ‖a i‖))] with n h
    exact (div_le_iff₀ (norm_pos_iff.mpr (ha i))).mp h
  have hy' : ∀ᶠ n : ℕ in atTop, ∀ i, (n:ℝ) * ‖y i‖ < ((n-2:ℕ):ℝ) * ρ := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [eventually_ge_atTop 2,
      hn.eventually (eventually_gt_atTop (2 * ρ / (ρ - ‖y i‖)))] with n h2 h
    have he : 2 * ρ < (n:ℝ) * (ρ - ‖y i‖) := (div_lt_iff₀ (sub_pos.mpr (hy i))).mp h
    rw [Nat.cast_sub h2, Nat.cast_ofNat]
    linarith only [he]
  have hb' : ∀ᶠ n : ℕ in atTop, ∀ i, ∀ j : Fin K, ‖(b i).coeff j.val‖ < (n:ℝ) := by
    exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
      hn.eventually (eventually_gt_atTop ‖(b i).coeff j.val‖)
  obtain ⟨n,h4,hl,ha₁,hy₁,hb₁⟩ := ((eventually_ge_atTop 4).and
    ((eventually_ge_atTop low).and (ha'.and (hy'.and hb')))).exists
  exact ⟨n,h4,hl,ha₁,fun i => ⟨hy₁ i,hb₁ i⟩⟩

theorem enrich (H : ℕ × List ℤ → ℕ) (x : OG.Input) (j : ℕ)
    (hp : OG.poly x.1 ≠ 0) (hd : 0 < x.2.2.2.1) (hk : 0 < x.2.2.2.2.1.length)
    (hj : j < AP.period (OG.width x.1 x.2.2.2.2.1)) (h : Query x j (0,[],4)) :
    ∃ p : Cert, 0 < p.1 ∧ 0 < p.2.1.length ∧ 4 ≤ p.2.2 ∧
      H (p.1,p.2.1) ≤ p.2.2 ∧ Query x j p := by
  rcases x with ⟨P,l,r,d,c,v⟩
  obtain ⟨α,u,hu,m,hm,t,ht,ρ,a,w,b,y,hb,_⟩ := h
  obtain ⟨ha,hw⟩ := alg hp hd hk hj hu hm ht hb
  obtain ⟨s,z,hs,hz,he⟩ := exists_poly a w ha hw
  obtain ⟨n,h4,hl,ha',hy'⟩ := choose_size (K := width P c) (a := a) (b := b)
    (y := y) (ρ := ρ) (H (s,z)) (fun i => (hb.2.2.2.2.1 i).1)
      (fun i => (hb.2.2.2.2.2.1 i).2.1)
  refine ⟨(s,z,n),hs,hz,h4,hl,α,u,hu,m,hm,t,ht,ρ,a,w,b,y,hb,fun _ => ?_⟩
  exact ⟨fun i => ⟨(he i).1, (he i).2, ha' i⟩, hy'⟩

end DG
