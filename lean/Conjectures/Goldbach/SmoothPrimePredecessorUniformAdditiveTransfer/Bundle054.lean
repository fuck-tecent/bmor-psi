import Mathlib
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle053

section
namespace SmoothPred.M2DetTailFibre

open scoped BigOperators
open Finset SmoothPred.M2DetBridge SmoothPred.M2GateFibre SmoothPred.M2ScalarFibre
  SmoothPred.M2LocalBound SmoothPred.M2GoodGram SmoothPred.M2GcdTails

noncomputable section

variable {R q t Q : ℕ} [NeZero R] [NeZero q] [NeZero t] [NeZero Q]

theorem card_vec_fibre (hR : R = t*Q) (y : Vec Q) :
    ((Finset.univ : Finset (Vec R)).filter (fun x => red x = y)).card = t^2 := by
  let hQ : Q ∣ R := ⟨t,hR.trans (Nat.mul_comm _ _)⟩
  let z := canonicalLift (N:=R) y
  have hz : red (q:=Q) z = y := red_canonical_lift hQ y
  rw [← Fintype.card_subtype]
  let E := (vecFibreEquiv hR z).trans (Equiv.subtypeEquivRight (fun l => by rw [hz]))
  rw [← Fintype.card_congr E, Fintype.card_prod, ZMod.card, pow_two]

omit [NeZero t] [NeZero Q] in
theorem red_scaled_gate (hqt : q = t*Q) (ht : t ≠ 0) (h u : Vec q) (e : ℕ) :
    (t : ZMod q)*det h u = ((t*e : ℕ) : ZMod q) ↔
      det (red (q:=Q) h) (red (q:=Q) u) = (e : ZMod Q) := by
  have hQ : Q ∣ q := ⟨t,hqt.trans (Nat.mul_comm _ _)⟩
  rw [red_det hQ, Nat.cast_mul]
  simpa only [Int.cast_one,Int.cast_natCast,mul_one,one_mul] using
    scalar_common_factor_iff hqt ht (1 : ℤ) (e : ℤ) (det h u)

omit [NeZero R] [NeZero q] [NeZero t] [NeZero Q] in
theorem primitive_after_gcd (s₁ s₂ q : ℕ) (hq : 0<q) :
    ((s₁ / ((s₁.gcd s₂).gcd q)).gcd (s₂ / ((s₁.gcd s₂).gcd q))).Coprime
      (q / ((s₁.gcd s₂).gcd q)) := by
  let t := (s₁.gcd s₂).gcd q
  have ht : 0<t := Nat.gcd_pos_of_pos_right _ hq
  have ht1 : t ∣ s₁ := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have ht2 : t ∣ s₂ := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have htq : t ∣ q := Nat.gcd_dvd_right _ _
  change (s₁/t).gcd (s₂/t) |>.Coprime (q/t)
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_of_mul_eq_mul_left ht
  rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, Nat.mul_div_cancel_left' ht1,
    Nat.mul_div_cancel_left' ht2,Nat.mul_div_cancel_left' htq,mul_one]

omit [NeZero R] [NeZero q] [NeZero t] [NeZero Q] in
theorem red_of_red (hRq : q ∣ R) (hQq : Q ∣ q) (h : Vec R) :
    red (q:=Q) (red (q:=q) h) = red (q:=Q) h := by
  apply Prod.ext <;> simp only [red,cast_cast_of_dvd hQq hRq]

omit [NeZero Q] in
theorem det_first_gate_count (hR : R = t*q) (h : Vec R) (d : ℕ)
    (hprim : jointlyCoprime q h) :
    ((Finset.univ : Finset (Vec R)).filter
      (fun l => det (red (q:=q) h) (red l) = (d : ZMod q))).card = q*t^2 := by
  let hq := red (q:=q) h
  obtain ⟨w,hbw⟩ := exists_det_one_of_coprime q h.1.val h.2.val hprim
  have hb : det hq w = 1 := by simpa only [hq,red,ZMod.cast_eq_val] using hbw
  let C (j : ZMod q) := {l : Vec R // red l = lin hq w j (d : ZMod q)}
  let P (l : Vec R) := det hq (red l) = (d : ZMod q)
  let E : Subtype P ≃ Sigma C :=
    { toFun := fun l => ⟨det (red l.val) w,⟨l.val,
        (reconstruct hq w (red l.val) hb).symm.trans (congrArg _ l.property)⟩⟩
      invFun := fun p => ⟨p.2.val, by
        change det hq (red p.2.val) = (d : ZMod q)
        rw [p.2.property,det_right_lin,hb,mul_one]⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun p => by
        have he : det (red p.2.val) w = p.1 := by
          rw [p.2.property,det_right_lin_coord hq w p.1 (d : ZMod q) hb]
        exact Sigma.ext he ((Subtype.heq_iff_coe_eq (fun l => by simp only [he])).mpr rfl) }
  change (Finset.univ.filter P).card = _
  rw [← Fintype.card_subtype, Fintype.card_congr E,Fintype.card_sigma]
  have hc (j : ZMod q) : Fintype.card (C j) = t^2 := by
    rw [Fintype.card_subtype]
    exact card_vec_fibre hR (lin hq w j (d : ZMod q))
  simp_rw [hc]
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,smul_eq_mul]

def badPartner (q d G : ℕ) (h l : Vec R) : Finset (Vec R) := by
  classical
  exact Finset.univ.filter (fun k =>
    det (red (q:=q) k) (red l) = (d : ZMod q) ∧ (G : ℝ)^4 < (detGcd q h k : ℝ))

omit [NeZero t] [NeZero Q] in
theorem bad_partner_mass {m : ℕ} (hR : R = m*q) (h l : Vec R) (d G : ℕ)
    (hG : 0 < G) (hd : d.gcd q ≤ G)
    (hl : det (red (q:=q) h) (red l) = (d : ZMod q)) :
    ((badPartner q d G h l).card : ℝ) ≤
      (q.divisors.card : ℝ) * (m : ℝ)^2 * (q : ℝ)/(G : ℝ)^2 := by
  classical
  let hRq : q ∣ R := ⟨m,hR.trans (Nat.mul_comm _ _)⟩
  let s := (red (q:=q) l).1.val
  let v := (red (q:=q) l).2.val
  let t := (s.gcd v).gcd q
  have ht0 : 0 < t := Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
  let _ : NeZero t := ⟨ht0.ne'⟩
  have hts : t ∣ s := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have htv : t ∣ v := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have htq : t ∣ q := Nat.gcd_dvd_right _ _
  let s₀ := s/t
  let v₀ := v/t
  let lq : Vec q := ((s₀ : ZMod q),(v₀ : ZMod q))
  let Q := q/t
  have hqQ : q = t*Q := (Nat.mul_div_cancel_left' htq).symm
  have hQ0 : 0 < Q := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) htq) ht0
  let _ : NeZero Q := ⟨hQ0.ne'⟩
  have hQq : Q ∣ q := Nat.div_dvd_of_dvd htq
  let lQ := red (q:=Q) lq
  have hs : t*s₀ = s := Nat.mul_div_cancel_left' hts
  have hv : t*v₀ = v := Nat.mul_div_cancel_left' htv
  have hscale : red (q:=q) l = scale (t : ZMod q) lq := by
    apply Prod.ext
    · change (red (q:=q) l).1 = (t : ZMod q)*(s₀ : ZMod q)
      rw [← Nat.cast_mul,hs,ZMod.natCast_zmod_val]
    · change (red (q:=q) l).2 = (t : ZMod q)*(v₀ : ZMod q)
      rw [← Nat.cast_mul,hv,ZMod.natCast_zmod_val]
  have hbase : (t : ZMod q)*det (red (q:=q) h) lq = (d : ZMod q) := by
    rw [← det_scale_right,← hscale]
    exact hl
  have htd : t ∣ d := by
    have he := congrArg (ZMod.castHom htq (ZMod t)) hbase
    simp only [map_mul,map_natCast,ZMod.natCast_self,zero_mul] at he
    exact (ZMod.natCast_eq_zero_iff d t).mp he.symm
  have htG : t ≤ G :=
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right d (NeZero.pos q)) (Nat.dvd_gcd htd htq)).trans hd
  let d₀ := d/t
  have htd₀ : t*d₀ = d := Nat.mul_div_cancel_left' htd
  have hgate (k : Vec R) (hk : det (red (q:=q) k) (red l) = (d : ZMod q)) :
      det (red (q:=Q) k) lQ = (d₀ : ZMod Q) := by
    rw [hscale,det_scale_right,← htd₀] at hk
    have he := (red_scaled_gate hqQ (NeZero.ne t) (red (q:=q) k) lq d₀).mp hk
    simpa only [red_of_red hRq hQq,lQ] using he
  obtain ⟨w,hbw⟩ := exists_det_one_of_coprime Q s₀ v₀ (primitive_after_gcd s v q (NeZero.pos q))
  have hb : det lQ w = 1 := by
    simpa only [lQ,lq,red,ZMod.cast_natCast hQq] using hbw
  let A := det (red (q:=Q) h) w
  let L (j : ZMod Q) := lin lQ w (A+j) (-(d₀ : ZMod Q))
  have hneg (X Y : Vec Q) : det X Y = -det Y X := by unfold det; ring
  have hparam (k : Vec R) (hk : det (red (q:=q) k) (red l) = (d : ZMod q)) :
      red (q:=Q) k = L (det (red (q:=Q) k) w - A) := by
    have he := (reconstruct lQ w (red (q:=Q) k) hb).symm
    rw [hneg lQ, hgate k hk] at he
    simpa only [L,add_comm A,sub_add_cancel] using he
  have hdet (k : Vec R) (hk : det (red (q:=q) k) (red l) = (d : ZMod q)) :
      (ZMod.cast (det (red (q:=q) h) (red (q:=q) k)) : ZMod Q) =
        (det (red (q:=Q) k) w-A)*(d₀ : ZMod Q) := by
    have hH : red (q:=Q) h = lin lQ w A (-(d₀ : ZMod Q)) := by
      simpa only [A,sub_self,L,add_zero] using hparam h hl
    rw [← red_det hQq,red_of_red hRq hQq,red_of_red hRq hQq]
    let j := det (red (q:=Q) k) w-A
    have hK : red (q:=Q) k = L j := hparam k hk
    calc
      _ = det (lin lQ w A (-(d₀ : ZMod Q))) (L j) := by rw [← hH, ← hK]
      _ = j*(d₀ : ZMod Q) := by unfold L; rw [det_lin_pair,hb,mul_one]; ring
  let F (j : ZMod Q) := (Finset.univ : Finset (Vec R)).filter (fun k => red k = L j)
  let T : ℝ := (G : ℝ)^3
  have hG0 : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have hT : 0<T := by unfold T; positivity
  have hsub : badPartner q d G h l ⊆ (badGcd Q T).biUnion F := by
    intro k hk
    obtain ⟨hk, hbig⟩ := (Finset.mem_filter.mp hk).2
    let j := det (red (q:=Q) k) w-A
    let δ := (det (red (q:=q) h) (red (q:=q) k)).val
    have hEq : ((δ : ℤ) : ZMod Q) = (((j.val : ℤ)*(d₀ : ℤ) : ℤ) : ZMod Q) := by
      rw [Int.cast_natCast,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val]
      simpa only [δ,j,ZMod.cast_eq_val] using hdet k hk
    have harr := bad_det_gcd_bound (Q:=Q) t ht0 (δ : ℤ) (j.val : ℤ) (d₀ : ℤ) hEq
    simp only [Int.natAbs_natCast,htd₀,← hqQ] at harr
    have hJ : T < (j.val.gcd Q : ℝ) := by
      by_contra! hno
      have hh : (δ.gcd q : ℝ) ≤ (d.gcd q : ℝ)*(j.val.gcd Q : ℝ) := by exact_mod_cast harr
      have hn : (δ.gcd q : ℝ) ≤ (G : ℝ)*T :=
        hh.trans (mul_le_mul (by exact_mod_cast hd) hno (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      change (G : ℝ)^4 < (δ.gcd q : ℝ) at hbig
      have hx : (G : ℝ)^4 = (G : ℝ)*T := by unfold T; ring
      exact (not_le_of_gt hbig) (hx.symm ▸ hn)
    exact Finset.mem_biUnion.mpr ⟨j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hJ⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hparam k hk⟩⟩
  have hRt : R = (m*t)*Q := by rw [hR,hqQ,mul_assoc]
  have hF (j : ZMod Q) : (F j).card = (m*t)^2 := by
    have hmt : 0 < m*t := by
      have hm0 : 0 < m := Nat.pos_of_mul_pos_right (hR ▸ NeZero.pos R)
      exact Nat.mul_pos hm0 ht0
    let _ : NeZero (m*t) := ⟨hmt.ne'⟩
    exact card_vec_fibre hRt (L j)
  have hcard : (badPartner q d G h l).card ≤ (badGcd Q T).card*(m*t)^2 := by
    calc
      _ ≤ ((badGcd Q T).biUnion F).card := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ badGcd Q T, (F j).card := Finset.card_biUnion_le
      _ = _ := by simp [hF,smul_eq_mul]
  have hτ : (Q.divisors.card : ℝ) ≤ (q.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne q) hQq)
  calc
    _ ≤ ((badGcd Q T).card : ℝ)*((m : ℝ)*(t : ℝ))^2 := by exact_mod_cast hcard
    _ ≤ ((Q.divisors.card : ℝ)*((Q : ℝ)/T))*((m : ℝ)*(t : ℝ))^2 :=
      mul_le_mul_of_nonneg_right (bad_gcd_count Q hT) (by positivity)
    _ ≤ ((q.divisors.card : ℝ)*((Q : ℝ)/T))*((m : ℝ)*(t : ℝ))^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ (by positivity)) (by positivity)
    _ = (q.divisors.card : ℝ)*(m : ℝ)^2*(q : ℝ)*(t : ℝ)/T := by
      have he : (q : ℝ) = (t : ℝ)*(Q : ℝ) := by exact_mod_cast hqQ
      rw [he]
      ring
    _ ≤ (q.divisors.card : ℝ)*(m : ℝ)^2*(q : ℝ)*(G : ℝ)/T := by
      have htc : (t : ℝ) ≤ (G : ℝ) := by exact_mod_cast htG
      have hA : 0 ≤ (q.divisors.card : ℝ)*(m : ℝ)^2*(q : ℝ) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htc hA) hT.le
    _ = _ := by
      change (q.divisors.card : ℝ)*(m : ℝ)^2*(q : ℝ)*(G : ℝ)/(G : ℝ)^3 =
        (q.divisors.card : ℝ)*(m : ℝ)^2*(q : ℝ)/(G : ℝ)^2
      have h2 : ((G : ℝ)^2) ≠ 0 := pow_ne_zero _ hG0.ne'
      have h3 : ((G : ℝ)^3) ≠ 0 := pow_ne_zero _ hG0.ne'
      have hdiv : (G : ℝ)/(G : ℝ)^3 = 1/(G : ℝ)^2 :=
        (div_eq_div_iff h3 h2).mpr (by ring)
      rw [mul_div_assoc,hdiv,← mul_div_assoc,mul_one]




end
end SmoothPred.M2DetTailFibre

end


