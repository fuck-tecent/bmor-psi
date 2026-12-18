import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Comparison

namespace SignedDebit.Sieve
open Finset Filter MidpointWindow MidpointRows MidpointSeed MidpointDebit Euler
open scoped Classical Topology
noncomputable section

lemma power_exponent {N r : ℕ} (hn : 2 ≤ N) (hr : r.Prime) :
    (N:ℝ)^(exponent N r) = r :=
  Real.rpow_logb (by positivity) (ne_of_gt (by exact_mod_cast hn : (1:ℝ) < N))
    (by exact_mod_cast hr.pos)

lemma form_base {N q r : ℕ} [Fact q.Prime] (hn : 2 ≤ N) (hr : r ∈ outer N q)
    {a s : ℝ} (ha : cutoff ≤ a) (hu : a ≤ exponent N r) (he : a*s = c-exponent N r) :
    Form N q r r a s := by
  obtain ⟨_,hp,hc,_⟩ := mem_filter.mp hr
  have hx := (outer_bounds hn hr).2
  have hh := power_exponent hn hp
  have hl := (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (by omega : 1 ≤ N) : (1:ℝ) ≤ N) hu).trans_eq hh
  exact ⟨hp,hp,by simpa [marked] using hc,ha,
    (hu.trans hx.le).trans (by norm_num [yStar]),hl,hl,
    by rw [he,sub_sub_cancel,hh]; simp [marked]⟩

lemma base_rows (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      ∀ r ∈ outer N q,
        let x := exponent N r
        ((baseSet N q r).card:ℝ) ≤
        ((if modified N r then (2+2*tail)/(c-x) else basic x)+ε)*scale N q r +
          costError B N q r r := by
  filter_upwards [base_estimate B tail he,base_estimate B 0 he,eventually_ge_atTop (2:ℕ)]
    with N h h' hn
  intro hev q inst hq r hr x
  have hl := (outer_bounds hn hr).1
  have hu := (outer_bounds hn hr).2
  have hb : 0 < c-x := sub_pos.mpr (hu.trans (by norm_num [yStar,c]))
  have hx : (N:ℝ)^x = r := power_exponent hn (mem_filter.mp hr).2.1
  have hh : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hγ := Real.exp_pos Real.eulerMascheroniConstant
  by_cases hm : modified N r
  · rw [ite_eq_left hm]
    have h2 : x ≤ c/2 := hm.2
    have ha : cutoff ≤ (c-x)*u := by
      unfold c at h2
      unfold cutoff c u
      linarith
    have hx' : x₀ ≤ x := hl
    have hax : (c-x)*u ≤ x := by
      unfold x₀ at hx'
      unfold c u
      linarith
    have hf := form_base hn hr ha hax (s := 1/u) (by unfold u; ring)
    have hm' : baseCut N r = (N:ℝ)^((c-x)*u) := by rw [baseCut,ite_eq_left hm]; rfl
    have hcap := h hev q hq r _ _ hf (by norm_num [u]) (by norm_num [u]) hm'.ge (by
      intro d hd hd'
      exact upper_formula (by unfold u; linarith) (by linarith))
    have hid : cap tail (1/u)*amp/((c-x)*u) = (2+2*tail)/(c-x) := by
      have hh' : 0 < u := by norm_num [u]
      unfold cap amp
      rw [Real.exp_neg]
      field_simp
    rw [hid] at hcap
    exact hcap
  · rw [ite_eq_right hm]
    have hlo : c/2 < x := lt_of_not_ge fun he => hm ⟨hl,he⟩
    have hhi : x < yStar := hu
    have hkx : k ≤ x := (by norm_num [k,c] : k ≤ c/2).trans hlo.le
    have hk : 0 < k := by norm_num [k]
    have ha : cutoff ≤ (c-x)/2 := by
      unfold yStar at hhi
      unfold cutoff c; linarith
    have hak : (c-x)/2 ≤ k := by
      unfold c at hlo
      unfold c k; linarith
    have hf := form_base hn hr ha (hak.trans hkx) (s := 2) (by dsimp [x]; ring)
    have hrow : (N:ℝ)^((c-x)/2) ≤ baseCut N r := by
      rw [baseCut,ite_eq_right hm,rowCut,min_eq_right]
      · exact Real.rpow_le_rpow_of_exponent_le hh hak
      · exact (Real.rpow_le_rpow_of_exponent_le hh hkx).trans_eq hx
    have hcap := h' hev q hq r _ _ hf (by norm_num) (by norm_num) hrow (by
      intro d hd _
      simp [bigF,cap,show 2-d ≤ 3 by linarith])
    have hid : cap 0 2*amp/((c-x)/2) = basic x := by
      unfold cap amp basic
      rw [Real.exp_neg]
      field_simp
      <;> ring
    rw [hid] at hcap
    exact hcap

end
end SignedDebit.Sieve
