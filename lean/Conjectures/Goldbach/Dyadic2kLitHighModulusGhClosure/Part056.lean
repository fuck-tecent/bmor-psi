import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part055


/- Source module R17GramRapid

-/
set_option maxHeartbeats 600000 in
set_option maxRecDepth 4000 in
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {H N R e F B C j k : ℕ} [NeZero e] {s : Bool} {P : Finset (ℕ×ℕ)}
  {ξ : ℤ → ℕ×ℕ → ℂ} {δ Z ε : ℝ}

theorem r17_smooth_raw (h : R6Rapid H j δ ε)
    (hH : 64 ≤ H) (hr : 0 < R) (hn : 0 < N) (hR : R ≤ H)
    (hF : F ≤ H) (hB : B ≤ H) (hC : C ≤ H^3) (he : e ≤ H^2)
    (hc : 0 < C) (hP : P ⊆ r5PhysP s H R e)
    (hx : ∀ p ∈ P, ∀ q ∈ P, (p.1 * q.1).Coprime (p.2 * q.2))
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1)
    (hδ : 0 < δ) {α : ℤ} (hs : α = 1 ∨ α = -1)
    (hgeo : ‖r16Truncated e H α (r5CSlot C e) (fun c => r5CW ((c:ℝ)/C))
      r5DispersionSchwartzTest N B (Icc 1 F) P ξ (r6DispY N e C δ)‖ ≤ Z) :
    ‖r3Combined e H α (r5CSlot C e) (fun c => r5CW ((c:ℝ)/C))
      r5DispersionSchwartzTest N B (Icc 1 F) P ξ r3Nonzero‖ ≤ ε + Z := by
  let T := r5WSize (!s) R
  have hT : T ≤ H := (r6_T_size s hr).2.1.trans hR
  have hw := r6_second_poly hH hR hT hF hB hC e
  obtain ⟨hx',hl⟩ := r6_second_lengths hH hn hT he hC
  let X := 4*T^2*(2*C)
  have ht := h (64*(F:ℝ)*B^2*R^2*T^2*(r5CSlot C e).card) X (((e*X:ℕ):ℝ)/N)
    (by positivity) (by exact_mod_cast hw) (Nat.cast_nonneg _) (by exact_mod_cast hx')
    (by positivity) hl
  have ha (c : ℕ) (_ : c ∈ r5CSlot C e) : |r5CW ((c:ℝ)/C)| ≤ 1 :=
    (abs_of_nonneg (r5_CW_unit _).1).le.trans (r5_CW_unit _).2
  have hK := (r5_wsize_mul s R).ge
  have hm := r16_total_tail (e:=e) hr (r5_wsize_pos (!s) hr) hK hc (H:ℤ) hs
    (r5CSlot C e) (filter_subset _ _) (fun c => r5CW ((c:ℝ)/C)) zero_le_one ha
    r5DispersionSchwartzTest (Nat.cast_pos.mpr hn) B (Icc 1 F) P (Subset.refl _)
    (fun _ hr' => r5_physP_slots (hP hr')) hx ξ hξ j hδ (r6DispY N e C δ) (fun _ _ => le_rfl)
  dsimp only at hm
  rw [one_mul,← mul_assoc] at hm
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (hm.trans ht) hgeo)

theorem r17_smooth_geo (hk : H = 2^k) (hr : 0 < R) (hn : 0 < N)
    (hc : 0 < C) (hp : P ⊆ r5PhysP s H R e)
    (hx : ∀ p ∈ P, ∀ q ∈ P, (p.1 * q.1).Coprime (p.2 * q.2))
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1)
    (hgeo : ∀ α : ℤ, α = 1 ∨ α = -1 →
      ‖r3Combined e H α (r5CSlot C e) (fun c => r5CW ((c:ℝ)/C))
        r5DispersionSchwartzTest N B (Icc 1 F) P ξ r3Nonzero‖ ≤ ε) :
    r5SmoothSquare H N e F B C P ξ ≤ r6GeoCost s N R e F B C k 0 ε 0 := by
  subst H
  have ha (c : ℕ) (_ : c ∈ r5CSlot C e) : |r5CW ((c:ℝ)/C)| ≤ 1 :=
    (abs_of_nonneg (r5_CW_unit _).1).le.trans (r5_CW_unit _).2
  have hw (b : ℕ) (_ : b ∈ r5MS N) : |r5Weight N b| ≤ 1 :=
    (abs_of_nonneg (r5_weight_nonneg _ _)).le.trans (r5DispersionTest_mem_unit _).2
  have hK : R ≤ r5WSize s R * r5WSize (!s) R := (r5_wsize_mul _ _).ge
  refine (le_abs_self _).trans ?_
  have h := r17_full_square_le (k:=k) (e:=e) hr (r5_wsize_pos (!s) hr) hK hc
    (r5CSlot C e) (r5MS N) (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
    (fun _ h => (mem_Ioc.mp h).2) (fun c => r5CW ((c:ℝ)/C)) (r5Weight N)
    zero_le_one zero_le_one ha hw r5DispersionSchwartzTest (by exact_mod_cast hn)
    (r5_sample_support hn) (fun _ _ => rfl) B (Icc 1 F) P (Subset.refl _)
    (fun _ h => r5_physP_slots (hp h)) hx (fun _ h => (r5_physP_bounds (hp h)).2.2.2.2)
    ξ hξ hgeo
  simpa only [r6GeoCost,r6OffCost,r5SmoothSquare,zero_mul,mul_zero,add_zero,mul_one,one_mul] using h

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17GramUpstream

-/
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r17_square (h : R17SmoothNonzero) : R16SmoothSquare := by
  intro J P
  have hu : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨j,hj⟩ := r6_rapid 2 (show 0 < r6η by unfold r6η;norm_num)
  filter_upwards [h J P,hu.eventually hj,hu.eventually_ge_atTop 64] with k hz ht hH
  intro H hh hl M N Q D R A₀ A hp hsc hg x hx hm' e he
  letI : NeZero e := ⟨(r4_aux_pos he).ne'⟩
  let s := r5DispShort H N
  let F := r6DispF N Q D (r4ZeroE H N)
  let B := r6DispB M Q D R (r6BoxU H)
  have hδ : 0 < r6BoxU H := Real.rpow_pos_of_pos r6_pos _
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hN : N ≤ H := (Nat.le_mul_of_pos_left N (hn.trans_le hp.order)).trans hp.upper
  have hR : R ≤ H := (Nat.le_mul_of_pos_left R (by decide : 0 < 2)).trans hg.rmax
  have hE : r4ZeroE H N ≤ H :=
    ((Nat.le_mul_of_pos_left _ (Nat.mul_pos hsc.qpos hsc.dpos)).trans hg.qde).trans hN
  have h₂ : 2 ≤ H := (by decide : 2 ≤ 64).trans hH
  have h₃ : 3 ≤ H := (by decide : 3 ≤ 64).trans hH
  have he' : e ≤ H^2 :=
    (r4_zero_aux_mem he).2.trans ((Nat.mul_le_mul h₂ hE).trans_eq (sq H).symm)
  have hf : R6Up H F x.f := r6_fit_F hx hg
  have hb : R6Up H ((2*B:ℕ):ℝ) x.b := r17_fit_double hx
  have hF : F ≤ H := by
    obtain ⟨hf',hb'⟩ := r6_cut_pos hn (hn.trans_le hp.order) hsc.qpos hsc.dpos hsc.rpos
      (r4_zero_e_pos (by positivity : 0 < (2^k:ℕ)) N) hδ
    exact (r6_cuts_upper hsc.rpos hf' hb' hg.height).1
  have hB := r17_second_unit hx hb
  have hmain := r17_cost_square (show H = 2^k by rfl) hl hx hf hb hg.nlarge he
  have hgeo := hz hl M N Q D R A₀ A hp hsc hg x hx hm' e he
  intro d hd t ht' c hc y hy
  refine le_trans ?_ hmain.le
  refine r5_square_bound hsc.rpos hg.nlarge ?_
    (fun j _ r hr' => r17_xi_bound hc hsc.rpos d M B y t j hr') ?_
  · intro C _
    simp only [r6GeoCost,r6OffCost,zero_mul,mul_zero,add_zero]
    positivity
  intro C hC P' hP' hcross hξ
  have hcop : ∀ p ∈ P', ∀ q ∈ P', p.1.Coprime q.2 := fun p hp q hq =>
    (hcross p hp q hq).of_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  obtain ⟨hc₀,_,hc'⟩ := r5_centers_range hg.nlarge hC
  have hC' : C ≤ H^3 :=
    hc'.trans ((Nat.mul_le_mul h₃ (Nat.mul_le_mul hN
      ((r6_T_size s hsc.rpos).1.trans hR))).trans_eq (by ring))
  refine r17_smooth_geo (show H = 2^k by rfl) hsc.rpos hn hc₀ hP' hcross hξ ?_
  intro α hα
  exact r17_smooth_raw ht hH hsc.rpos hn hR hF hB hC' he' hc₀ hP' hcross hξ hδ hα
    (hgeo d hd t ht' c hc y hy C hC P' hP' hcop α hα).le

theorem frozen_of_smooth_nonzero (h : R17SmoothNonzero) : Frozen :=
  frozen_of_smooth_square (r17_square h)

end
end Goldbach.Dyadic2k.HighModulus
end

