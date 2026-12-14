import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Front
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Plane

/-! Sum the independent repeats at the resolution of the input grid.
One dyadic selection on the number of common label pairs suffices. -/

namespace Worst23
open Finset AddCircle WnqmGoldbach19 WnqmGoldbach19.Boxes WnqmGoldbach19.Collision WnqmGoldbach19.Sample
open scoped Classical
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

noncomputable def common (S : Finset ℕ) (D : ℕ) (x y : (AddCircle (1:ℝ))) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun p => cell D (p.1 • x) = cell D (p.2 • y)

def twoDirections (P : Finset (ℕ × ℕ)) : Prop :=
  ∃ i ∈ P, ∃ k ∈ P, i.1*k.2 ≠ i.2*k.1

noncomputable def richSize (P : Finset (ℕ × ℕ)) : ℕ := if twoDirections P then P.card else 0

theorem richSize_le (P : Finset (ℕ × ℕ)) : richSize P ≤ P.card := by
  unfold richSize
  split <;> omega

theorem lift_cells {D s t : ℕ} (hd : 0 < D) {x y : ℝ}
    (he : cell D (s • (x : (AddCircle (1:ℝ)))) = cell D (t • (y : (AddCircle (1:ℝ))))) :
    |(s:ℝ)*x - t*y - round ((s:ℝ)*x - t*y)| ≤ 1/(D:ℝ) := by
  have hu := cell_close hd he
  rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul,nsmul_eq_mul,
    ← AddCircle.coe_sub,UnitAddCircle.norm_eq] at hu
  exact hu.le

private theorem back {x : ℝ} {u h : ℤ} (hh : 0 < h) {R : ℝ}
    (he : |(h:ℝ)*x - u| ≤ R) : ‖h.toNat • (x:(AddCircle (1:ℝ)))‖ ≤ R := by
  have hc : (h.toNat:ℝ) = h := by exact_mod_cast Int.toNat_of_nonneg hh.le
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,hc,UnitAddCircle.norm_eq]
  exact (round_le _ u).trans he

variable {N A B D J : ℕ} {X K V : ℝ} {Q S : Finset ℕ} {θ : ℕ → (AddCircle (1:ℝ))}

theorem Table.fine (h : Table X K Q θ V A B S) (b : Budget N X K) (he : D = 1024*B) :
    6*(↑(stretch*A:ℕ):ℝ)^2 < D ∧ 18*(↑(stretch*A:ℕ):ℝ)^2 ≤ 4*X^2 := by
  have hk : 4*(stretch:ℝ) ≤ K := by
    refine le_trans ?_ b.big
    unfold stretch
    push_cast
    norm_num
  have ha : (↑(stretch*A:ℕ):ℝ) ≤ K*A := by
    rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right b.const_le (Nat.cast_nonneg _)
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha 2)
    (by norm_num)) (h.sizes.2.2.trans_le (Nat.cast_le.mpr (by omega))),?_⟩
  have hx : 8*(↑(stretch*A:ℕ):ℝ) ≤ X := by
    rw [Nat.cast_mul]
    linarith only [h.sizes.1,mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg A)]
  linarith only [pow_le_pow_left₀ (by positivity) hx 2,sq_nonneg X]

private theorem directions_return {x y : (AddCircle (1:ℝ))} (hd : 0 < D) (hj : 0 < J)
    (hl : ∀ s ∈ S, s ≤ stretch*A) (hf : 6*(↑(stretch*A:ℕ):ℝ)^2 < D)
    (hc : J ≤ richSize (common S D x y)) :
    (returns x y (18*(↑(stretch*A:ℕ):ℝ)^2/J) (18*(↑(stretch*A:ℕ):ℝ)/(D*J))).Nonempty := by
  let P := common S D x y
  let a := Additive.offset x
  let b := Additive.offset y
  have ha : (a:(AddCircle (1:ℝ))) = x := Additive.offset_coe _
  have hb : (b:(AddCircle (1:ℝ))) = y := Additive.offset_coe _
  have hp : twoDirections P := by
    by_contra hn
    change J ≤ richSize P at hc
    rw [richSize,ite_eq_right hn] at hc
    omega
  let s (i : ℕ × ℕ) : ℤ := i.1
  let t (i : ℕ × ℕ) : ℤ := i.2
  let j (i : ℕ × ℕ) := round ((i.1:ℝ)*a-i.2*b)
  have hs (i) (hi : i ∈ P) : |(s i:ℝ)| ≤ (↑(stretch*A:ℕ):ℝ) := by
    simpa [s] using (Nat.cast_le (α:=ℝ)).mpr (hl _ (mem_product.mp (mem_filter.mp hi).1).1)
  have ht (i) (hi : i ∈ P) : |(t i:ℝ)| ≤ (↑(stretch*A:ℕ):ℝ) := by
    simpa [t] using (Nat.cast_le (α:=ℝ)).mpr (hl _ (mem_product.mp (mem_filter.mp hi).1).2)
  have herr (i) (hi : i ∈ P) : |(s i:ℝ)*a-t i*b-j i| ≤ 1/(D:ℝ) := by
    have hh : cell D (i.1 • (a:(AddCircle (1:ℝ)))) = cell D (i.2 • (b:(AddCircle (1:ℝ)))) := by
      rw [ha,hb]; exact (mem_filter.mp hi).2
    simpa only [s,t,j,Int.cast_natCast] using lift_cells hd hh
  have hinj : Set.InjOn (fun i => (s i,t i)) (P : Set (ℕ × ℕ)) := by
    intro i _ k _ e
    simpa only [s,t,Prod.mk.injEq,Nat.cast_inj,Prod.ext_iff] using e
  obtain ⟨u,hu,v,hv,hne⟩ := hp
  have hne' : s u*t v - t u*s v ≠ 0 := sub_ne_zero.mpr (by unfold s t; exact_mod_cast hne)
  have hJP : (J:ℝ) ≤ P.card := Nat.cast_le.mpr (hc.trans (richSize_le _))
  obtain ⟨k,r,w,hk,hku,hkr,hkw⟩ := Plane.simultaneous (Nat.cast_pos.mpr hj) hJP hf hs ht herr hinj
    ⟨u,hu,v,hv,hne'⟩
  refine ⟨k.toNat,(mem_returns (by positivity)).mpr ⟨by omega,?_,?_,?_⟩⟩
  · rwa [show (k.toNat:ℝ) = k by exact_mod_cast Int.toNat_of_nonneg hk.le]
  · rw [← ha]; exact back hk hkr
  · rw [← hb]; exact back hk hkw

theorem Table.rich_rows (h : Table X K Q θ V A B S) (rd : Ready N X K Q θ V)
    (he : D = 1024*B) {i : ℕ} (hi : i ∈ Q) (hj : 0 < J) {U : Finset ℕ}
    (hu : U ⊆ Q) (hh : ∀ r ∈ U, J ≤ richSize (common S D (θ i) (θ r))) :
    let z := X*A/B
    (U.card:ℝ) ≤ 20*(K*X^(1/6:ℝ))*((K*z/J)^3 + 2*(K*z/J)^2) := by
  intro z
  have hb := h.bp
  have ha := h.ap
  have hd : 0 < D := by omega
  have hx := rd.xp
  have hk := rd.kp
  let W : ℝ := 18*(↑(stretch*A:ℕ):ℝ)^2/J
  let R : ℝ := 18*(↑(stretch*A:ℕ):ℝ)/(D*J)
  have hc : 72*(stretch:ℝ)^2 ≤ K := by
    refine le_trans ?_ rd.big
    unfold stretch
    push_cast
    norm_num
  have hW : W ≤ X*(K*z/J) := by
    unfold W z
    rw [Nat.cast_mul]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h.broad.rect (by positivity : 0 ≤ 18*(stretch:ℝ)^2),
      mul_le_mul_of_nonneg_right hc (sq_nonneg X)]
  have hR : R ≤ K*z/J/X := by
    have hh' : 18*(stretch:ℝ) ≤ K := by
      refine le_trans ?_ rd.big
      unfold stretch
      push_cast
      norm_num
    have hbd : (B:ℝ) ≤ D := Nat.cast_le.mpr (by omega)
    unfold R z
    rw [Nat.cast_mul]
    field_simp
    exact (mul_le_mul hh' hbd (by positivity) hk.le).trans_eq (by ring)
  have hmax : W ≤ 4*X^2 := (div_le_self (by positivity : 0 ≤ 18*(↑(stretch*A:ℕ):ℝ)^2)
    (by exact_mod_cast hj : 1 ≤ (J:ℝ))).trans (h.fine rd.toBudget he).2
  obtain ⟨ho,hlo,hhi⟩ := rd.orders _ hi
  have hret := Orbit.return_row hx (by norm_num : (0:ℝ)<2) (by positivity) rd.folded ho hlo hhi
    (by unfold W; positivity) (by unfold R; positivity) (by unfold z; positivity) hW hR hmax
  apply le_trans _ hret
  calc
    _ = ∑ _r ∈ U, (1:ℝ) := by simp
    _ ≤ ∑ r ∈ U, ((returns (θ i) (θ r) W R).card:ℝ) := by
      refine sum_le_sum fun r hr => Nat.one_le_cast.mpr (card_pos.mpr ?_)
      exact directions_return hd hj (fun s hs => (h.labels s hs).2) (h.fine rd.toBudget he).1 (hh _ hr)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => Nat.cast_nonneg _)


private theorem dyad_price {K z J F : ℝ} (hk : 160 ≤ K) (hz : 0 ≤ z)
    (hj : 1 ≤ J) (hf : 0 ≤ F) :
    K * (20*(K*F)*((K*z/J)^3+2*(K*z/J)^2)*(2*J)^2) ≤ K^6*F*(z^3+z^2) := by
  have hj' := zero_lt_one.trans_le hj
  have hk' : 1 ≤ K := by linarith only [hk]
  have hh : (K*z/J)^3*J^2 ≤ (K*z)^3 := by
    rw [show (K*z/J)^3*J^2 = (K*z)^3/J by field_simp]
    exact div_le_self (by positivity) hj
  have ht : (K*z/J)^2*J^2 = (K*z)^2 := by field_simp
  have he : ((K*z/J)^3+2*(K*z/J)^2)*J^2 ≤ 2*K^3*(z^3+z^2) := by
    rw [add_mul,mul_assoc 2,ht]
    have hu : K^2 ≤ K^3 := pow_le_pow_right₀ hk' (by norm_num)
    linarith only [hh, mul_le_mul_of_nonneg_right hu (sq_nonneg z),
      show 0 ≤ K^3*z^3 by positivity]
  calc
    _ = 80*K^2*F*(((K*z/J)^3+2*(K*z/J)^2)*J^2) := by ring
    _ ≤ 80*K^2*F*(2*K^3*(z^3+z^2)) := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ K^5*F*(z^3+z^2))]

/-- Summed square of the number of label pairs on row pairs with two
distinct directions. The selected dyad does not depend on any record. -/
theorem Table.rich_sum (h : Table X K Q θ V A B S) (rd : Ready N X K Q θ V)
    (he : D = 1024*B) {i : ℕ} (hi : i ∈ Q) :
    let z := X*A/B
    (∑ r ∈ Q, (richSize (common S D (θ i) (θ r)):ℝ)^2) ≤
      K^6*X^(1/6:ℝ)*(z^3+z^2) := by
  intro z
  have hx := rd.xp
  have hk := rd.kp
  have hz : 0 ≤ z := by unfold z; positivity
  let f (r : ℕ) := richSize (common S D (θ i) (θ r))
  have hf (r : ℕ) (_ : r ∈ Q) : f r ≤ S.card^2 := by
    apply (richSize_le _).trans
    simpa only [common,card_product,sq] using
      (card_filter_le (S ×ˢ S) (fun p => cell D (p.1 • θ i) = cell D (p.2 • θ r)))
  have hs : (S.card:ℝ) ≤ X := (Nat.cast_le.mpr h.card_labels).trans
    ((h.tiny rd.toBudget).le.trans (by linarith))
  have hd := rd.logs (S.card^2) (rd.up_to (by
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2).trans (pow_le_pow_right₀ rd.base (by norm_num))))
  change (∑ r ∈ Q, (f r:ℝ)^2) ≤ _
  rw [show (∑ r ∈ Q, (f r:ℝ)^2) = ↑(∑ r ∈ Q, (f r)^2) by push_cast; rfl]
  rcases eq_or_ne (∑ r ∈ Q, (f r)^2) 0 with h0|h0
  · rw [h0,Nat.cast_zero]; positivity
  obtain ⟨J,U,hu,hup⟩ := Dyad.exists_bucket Q f hf (by decide : 0 < 2) (Nat.pos_of_ne_zero h0)
  have hcard := h.rich_rows rd he hi hu.pos hu.subset (fun r hr => (hu.bounds hr).1)
  have hu' : (U.card:ℝ) ≤ 20*(K*X^(1/6:ℝ))*((K*z/J)^3 + 2*(K*z/J)^2) := hcard
  apply (Nat.cast_le (α:=ℝ) |>.mpr hup).trans
  push_cast
  apply le_trans _ (dyad_price (le_trans (by norm_num) rd.big) hz
    (Nat.one_le_cast.mpr hu.pos) (Real.rpow_nonneg hx.le (1/6:ℝ)))
  exact mul_le_mul hd (mul_le_mul_of_nonneg_right hu' (sq_nonneg _)) (by positivity) hk.le


end Worst23
