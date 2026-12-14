import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.Fees

/-! Sum over the smaller label first, keeping both endpoints of each interval.
The triangular moment and marginal estimate are from Goldbach-Proofs,
PortWangSieveSbbSameBandPairLowerPremise.GridFee (original GridCell).
For a shared endpoint only one of the incident intervals is used. -/

open Finset
open private BB.Fee.price_sum BB.Fee.marginal from
  Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.GridFee
noncomputable section
namespace PM.Fee

variable {c : Cell} {P : Finset ℕ} {X w : ℕ → ℝ}

private theorem locate {x : ℝ} (ha : c.low ≤ x) (hb : x ≤ c.high) :
    ∃ i ∈ range 4, c.y i ≤ x ∧ x ≤ c.y i + c.dy := by
  by_cases h₁ : x ≤ c.y 1
  · exact ⟨0, by decide, by simpa [Cell.y] using ha, by simpa [Cell.y] using h₁⟩
  by_cases h₂ : x ≤ c.y 2
  · exact ⟨1, by decide, le_of_not_ge h₁,
      by norm_num [Cell.y] at h₂ ⊢; linarith⟩
  by_cases h₃ : x ≤ c.y 3
  · exact ⟨2, by decide, le_of_not_ge h₂,
      by norm_num [Cell.y] at h₃ ⊢; linarith⟩
  exact ⟨3, by decide, le_of_not_ge h₃,
    by norm_num [Cell.y, Cell.dy]; linarith⟩

private theorem interval (hc : c.Valid) (he : c.low ≤ c.high) {i : ℕ} (hi : i ∈ range 4) :
    0.01 ≤ c.y i ∧ c.y i + c.dy ≤ c.high ∧ 0 ≤ c.dy := by
  have h₀ : 0 ≤ c.dy := by unfold Cell.dy; linarith
  have hl : 0.01 ≤ c.low := by unfold Cell.low; linarith [hc.shi]
  have hi' : (i:ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
  refine ⟨hl.trans (le_add_of_nonneg_right (by positivity)), ?_, h₀⟩
  unfold Cell.y
  have hh : c.low + 4*c.dy = c.high := by unfold Cell.dy; ring
  linarith [mul_le_mul_of_nonneg_right hi' h₀]

private theorem part_sum (hc : c.Valid) (hm : BB.Fee.Distribution P X w)
    (ht : c.t < c.h) (he : c.low ≤ c.high) {i : ℕ} (hi : i ∈ range 4)
    (Q : Finset ℕ) (S : ℕ → Finset ℕ)
    (hq : ∀ q ∈ Q, q ∈ P ∧ c.y i ≤ X q ∧ X q ≤ c.y i + c.dy)
    (hp : ∀ q ∈ Q, ∀ p ∈ S q, p ∈ P ∧ X q ≤ X p ∧ 0 ≤ c.d - X p - 3*X q ∧
      c.d - X p - 3*X q ≤ c.h - c.s) :
    (∑ q ∈ Q, w q * ∑ p ∈ S q, w p * BB.Fee.price (X q) (c.d - 3*X q - X p)) ≤
      c.part i := by
  obtain ⟨hl,hu,hdy⟩ := interval hc he hi
  have hy : 0 < c.y i := by linarith
  have hhigh := min_le_left (0.09:ℝ) (c.d/4)
  have hhigh' := min_le_right (0.09:ℝ) (c.d/4)
  change c.high ≤ 0.09 at hhigh
  change c.high ≤ c.d/4 at hhigh'
  have hd : 0 ≤ min (c.h-c.s) (c.d-4*c.y i) := by
    exact le_min (by linarith [hc.st]) (by linarith)
  have hf : 0 ≤ c.F i := by unfold Cell.F; positivity
  have hmass : (∑ q ∈ Q, w q) ≤ (c.dy + 1/10^10) / c.y i := by
    refine BB.Fee.marginal hm hl (le_add_of_nonneg_right hdy) (by linarith) ?_ hq
    rw [div_mul_cancel₀ _ hy.ne']
    linarith
  let D := (4.01/(2*(c.y i)^2)*((c.F i)^2/2) + 0.009/(2*c.y i)*c.F i) / c.y i
  have hD : 0 ≤ D := by unfold D; positivity
  have hsum (q : ℕ) (hq' : q ∈ Q) :
      (∑ p ∈ S q, w p * BB.Fee.price (X q) (c.d - 3*X q - X p)) ≤ D := by
    have hxy := (hq q hq').2.1
    have hx := hy.trans_le hxy
    refine (BB.Fee.price_sum hm (z := c.d - 3*X q) (D := c.F i) (S := S q)
      hx hy hd le_rfl ?_).trans ?_
    · intro p hp'
      obtain ⟨hpP,hpq,h₁,h₂⟩ := hp q hq' p hp'
      have hd' : c.d ≤ 1 := by
        unfold Cell.d
        linarith [hc.hhi,hc.sS,hc.slo,hc.st,hc.tT]
      exact ⟨hpP, by linarith, hl.trans (hxy.trans hpq), hxy.trans hpq, by linarith,
        le_min (by linarith) (by linarith)⟩
    · unfold D
      gcongr
  calc
    _ ≤ ∑ q ∈ Q, w q * D := sum_le_sum fun q hq' =>
      mul_le_mul_of_nonneg_left (hsum q hq') (hm.nn q (hq q hq').1)
    _ ≤ (c.dy + 1/10^10) / c.y i * D := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hmass hD
    _ = c.part i := by
      unfold D Cell.part
      field_simp
      ring

theorem total {c : Cell} {P : Finset ℕ} {X w : ℕ → ℝ} {Fs : Finset (Finset ℕ)}
    {f : Finset ℕ → ℝ} (hc : c.Valid) (hm : BB.Fee.Distribution P X w)
    (hb : ∀ F ∈ Fs, Bad c P X w f F) : ∑ F ∈ Fs, f F ≤ c.fee := by
  unfold Cell.fee
  split
  next h =>
    have hpair (F : Finset ℕ) (hF : F ∈ Fs) :
        ∃ i q p : ℕ, i ∈ range 4 ∧ F = {p,q} ∧
          (q ∈ P ∧ c.y i ≤ X q ∧ X q ≤ c.y i + c.dy) ∧
          (p ∈ P ∧ X q ≤ X p ∧ 0 ≤ c.d - X p - 3*X q ∧ c.d - X p - 3*X q ≤ c.h - c.s) ∧
          f F ≤ w q * (w p * BB.Fee.price (X q) (c.d - 3*X q - X p)) := by
      obtain ⟨hFP,_,p,q,rfl,_,hl,hu,hqp,h₁,h₂,hf⟩ := hb F hF
      obtain ⟨i,hi,ha,hb'⟩ := locate hl hu
      refine ⟨i,q,p,hi,rfl,⟨hFP (by simp),ha,hb'⟩,⟨hFP (by simp),hqp,h₁,h₂⟩,hf.trans_eq ?_⟩
      rw [sub_right_comm c.d (X p) (3*X q)]
      ring
    choose! I Q P' hh using hpair
    rw [← sum_fiberwise_of_maps_to (g := I) (t := range 4) (fun F hF => (hh F hF).1)]
    refine sum_le_sum fun i hi => ?_
    let R := Fs.filter (fun F => I F = i)
    let T := fun q => R.filter (fun F => Q F = q)
    let S := fun q => (T q).image P'
    have hq (q : ℕ) (hq' : q ∈ R.image Q) : q ∈ P ∧ c.y i ≤ X q ∧ X q ≤ c.y i + c.dy := by
      obtain ⟨F,hF,rfl⟩ := mem_image.mp hq'
      obtain ⟨hF',rfl⟩ := mem_filter.mp hF
      exact (hh F hF').2.2.1
    have hp (q : ℕ) (_ : q ∈ R.image Q) (p : ℕ) (hp' : p ∈ S q) :
        p ∈ P ∧ X q ≤ X p ∧ 0 ≤ c.d - X p - 3*X q ∧ c.d - X p - 3*X q ≤ c.h - c.s := by
      obtain ⟨F,hF,rfl⟩ := mem_image.mp hp'
      obtain ⟨hF',rfl⟩ := mem_filter.mp hF
      exact (hh F (mem_filter.mp hF').1).2.2.2.1
    refine le_trans ?_ (part_sum hc hm h.1 h.2 hi (R.image Q) S hq hp)
    change (∑ F ∈ R, f F) ≤ _
    rw [← sum_fiberwise_of_maps_to (g := Q) (t := R.image Q)
      (fun F hF => mem_image_of_mem Q hF)]
    refine sum_le_sum fun q _ => ?_
    have hinj : Set.InjOn P' (T q) := by
      intro F hF G hG e
      obtain ⟨hF',hQF⟩ := mem_filter.mp hF
      obtain ⟨hG',hQG⟩ := mem_filter.mp hG
      calc
        F = {P' F,Q F} := (hh F (mem_filter.mp hF').1).2.1
        _ = {P' G,Q G} := by rw [e,hQF,hQG]
        _ = G := (hh G (mem_filter.mp hG').1).2.1.symm
    unfold S
    rw [sum_image hinj, mul_sum]
    refine sum_le_sum fun F hF => ?_
    obtain ⟨hF',hQF⟩ := mem_filter.mp hF
    rw [← hQF]
    exact (hh F (mem_filter.mp hF').1).2.2.2.2
  next h =>
    refine le_of_eq (sum_eq_zero fun F hF => ?_)
    obtain ⟨_,ht,_,_,_,_,hl,hu,_⟩ := hb F hF
    exact (h ⟨ht,hl.trans hu⟩).elim

end PM.Fee
end
