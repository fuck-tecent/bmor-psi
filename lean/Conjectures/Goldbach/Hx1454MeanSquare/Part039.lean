import Conjectures.Goldbach.Hx1454MeanSquare.Part031
import Conjectures.Goldbach.Hx1454MeanSquare.Part033
import Conjectures.Goldbach.Hx1454MeanSquare.Part034
import Conjectures.Goldbach.Hx1454MeanSquare.Part036
import Conjectures.Goldbach.Hx1454MeanSquare.Part037
import Conjectures.Goldbach.Hx1454MeanSquare.Part038

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.LiftGraphSupport -/
section
namespace HXMS19.LiftGraph

open Collision Finset Sample

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {X S K : ℕ} {J : Finset ℕ} {t : AddCircle (1 : ℝ)} {I : Finset (ℕ × ℕ)}
  {st : ℕ × ℕ}

private theorem band_dist {q : ℕ} {u v : AddCircle (1 : ℝ)} {r : ℝ}
    (hq : q ∈ band S) (h : ‖u - v‖ ≤ r) : dist (q • u) (q • v) ≤ 2 * (S : ℝ) * r := by
  rw [dist_eq_norm, ← smul_sub]
  apply norm_nsmul_le.trans
  have hq' := (mem_Ico.mp (mem_filter.mp hq).1).2.le
  exact mul_le_mul (by exact_mod_cast hq') h (norm_nonneg _) (by positivity)

private theorem support_close {b : ℕ × ℕ} (hK : 0 < K) (hst : st ∈ band S ×ˢ band S)
    (hb : 0 < loads J I (bin X K t) (band S) st b) :
    ‖st.1 • center K b.1 - st.2 • center K b.2‖ ≤ 4 * (S : ℝ) / K := by
  unfold loads at hb
  obtain ⟨p, hp, hn⟩ := exists_ne_zero_of_sum_ne_zero hb.ne'
  obtain ⟨x, hx⟩ := card_ne_zero.mp (Nat.cast_ne_zero.mp hn)
  obtain ⟨hv, _, _, _, _, rfl⟩ := mem_entries.mp hx
  obtain ⟨_, _, _, _, he⟩ := mem_vertices.mp hv
  have hcell : ‖orbitLabel X t (x.1, st.1) - orbitLabel X t (x.2, st.2)‖ < 1 / (K : ℝ) :=
    cell_close hK he
  
  have side (i : ℕ) {q : ℕ} (hq : q ∈ band S) :
      dist (p • orbitLabel X t (i, q)) (q • center K (bin X K t (i, p))) ≤
        2 * (S : ℝ) * (1 / (2 * (K : ℝ))) := by
    have hc : p • orbitLabel X t (i, q) = q • orbitLabel X t (i, p) :=
      smul_comm p q (t + ArcChoice.sample X i)
    rw [hc]
    exact band_dist hq (center_close hK (orbitLabel X t (i, p)))
  obtain ⟨hs, ht⟩ := mem_product.mp hst
  rw [← dist_eq_norm]
  refine (dist_triangle4_left (p • orbitLabel X t (x.1, st.1))
    (p • orbitLabel X t (x.2, st.2)) _ _).trans ?_
  exact (add_le_add (band_dist hp hcell.le) (add_le_add (side x.1 hs) (side x.2 ht))).trans_eq
    (by ring)

theorem support_pair (hK : 0 < K) (hS : 0 < S) (hst : st ∈ band S ×ˢ band S) :
    supportCost J (band S) (range K) I (bin X K t) st ^ 2 ≤
      specCost K (spanLen K S) (fun y => (Sample.n I (bin X K t) y)^2) st.1 *
      specCost K (spanLen K S) (fun y => (Sample.n I (bin X K t) y)^2) st.2 := by
  simp only [supportCost, pairWeight, mul_pow]
  refine specCost_pair (w := fun y => (Sample.n I (bin X K t) y)^2) hK hS
    (fun _ _ => sq_nonneg _) (filter_subset _ _) ?_
  exact fun _ hb => support_close hK hst (mem_filter.mp hb).2

end HXMS19.LiftGraph
end

/- Goldbach19.LiftGraph -/
section
namespace HXMS19.LiftGraph

open EndpointPowers Finset Sample

variable {Q W P B : ℝ} {X M S : ℕ} {J : Finset ℕ} {I : Finset (ℕ × ℕ)}
  {t : AddCircle (1 : ℝ)}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
private theorem select_retained (hM : 0 < M) (hS : 0 < S) (hMS : M < S^6)
    (hB : 0 < B) (hQ : 0 < Q) (hP : 0 ≤ P) (hBM : B ≤ (M:ℝ))
    (hJ : 0 < (J.card:ℝ)) (hPS : P*S/Q ≤ S)
    (h : TablePower.Retained J S M (bin X M t) (P*S/Q) W I)
    (ht : TwoCells I (bin X M t)) :
    let V := energy I (bin X M t) M
    let R := V^3 / (8*(J.card:ℝ)^2*S)
    let T := 2^28 * (S:ℝ)^3 * V * ((P/Q)^2 + V/(B*S))
    let D₀ := R^2 / (4*S*T*V)
    24 * (2^20*(S:ℝ)^2*J.card/W) * S ≤ D₀ →
      ∃ st ∈ band S ×ˢ band S, st.1 ≠ st.2 ∧ 0 < order J I (bin X M t) st ∧
        D₀ * (1 + S * Real.sqrt (order J I (bin X M t) st / V)) ≤
          degree J (band S) (range M) I (bin X M t) st ∧
        ∃ R : Finset ContactPath, Rich J (band S) (range M) I (bin X M t) st R := by
  intro V R T D₀ hlarge
  have hv : 0 < V := h.pos
  have hR : 0 < R := by unfold R; positivity
  have hT : 0 < T := by unfold T; positivity
  have hu := fejer_total (I := I) (g := bin X M t) (V := V)
    hM hS hMS hB hQ hP hBM (fun y _ => h.cells y) rfl
  have hm := retained_mass h (by positivity) hPS hS hJ
  have hA : ((band S).card:ℝ) ≤ S := Nat.cast_le.mpr (card_band_le S)
  have hg : ∀ w ∈ I, bin X M t w ∈ range M := fun w hw => mem_range.mpr (h.valid w hw)
  exact select_fixed hA hg ht (zero_le_one.trans h.one_le_mu) (fun y _ s _ => h.tags y s)
    (Nat.cast_pos.mpr hS) hT hv hR rfl (fun s _ => specCost_nonneg _ _ _ s) hu
    (fun _ hst => support_pair hM hS hst) hm hlarge

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem retained_graph (p : Params) (hQ : 1 < Q) (hgap : 2^629 < Q^p.gap)
    (hX : Q^2 = 4*(X:ℝ)) (hS : (S:ℝ) = Q^p.a) (hN : (J.card:ℝ) = Q^(p.ν-p.u))
    (hP : 0 ≤ P) (hPQ : P ≤ Q) (hM : M = ⌈1024*(4*(X:ℝ)/S)⌉₊)
    (hW : 2^227*(J.card:ℝ)*S^2*Q^(-p.u) ≤ W)
    (h : TablePower.Retained J S M (bin X M t) (P*S/Q) W I)
    (ht : TwoCells I (bin X M t)) :
    ∃ (r : Params) (st : ℕ × ℕ) (R : Finset ContactPath),
      r.u = p.u ∧ r.w = p.w ∧ r.d = p.d ∧ r.e₀ = r.u-r.σ ∧ r.π₀ = 0 ∧ r.ξ = 0 ∧
      st ∈ band S ×ˢ band S ∧ st.1 ≠ st.2 ∧ Rich J (band S) (range M) I (bin X M t) st R ∧
      Budget r Q (4*(X:ℝ)/S) S (order J I (bin X M t) st)
        (degree J (band S) (range M) I (bin X M t) st) := by
  let B := 4*(X:ℝ)/S
  have hq := zero_lt_one.trans hQ
  have hJ : 0 < (J.card:ℝ) := hN.symm ▸ Real.rpow_pos_of_pos hq _
  have hs : 0 < S := Nat.cast_pos.mp (hS.symm ▸ Real.rpow_pos_of_pos hq _)
  have hB : B = Q^2/S := by rw [hX]
  have hBp := TablePower.B_eq_rpow p hQ hS hB
  have hb : 0 < B := hBp.symm ▸ Real.rpow_pos_of_pos hq _
  have hBM : B ≤ (M:ℝ) := (le_mul_of_one_le_left hb.le (by norm_num : (1:ℝ) ≤ 1024)).trans
    (TablePower.grid_lower hM)
  have hm : 0 < M := Nat.cast_pos.mp (hb.trans_le hBM)
  have hMS : M < S^6 := by
    exact_mod_cast (TablePower.grid_le_Q_sq p hQ hgap hS hB hM).trans_lt
      (TablePower.Q_sq_lt_S_sixth p hQ hgap hS)
  obtain ⟨r, hu, hw, hd, he, hpi, hxi, hr, hμ, hF⟩ :=
    retained_density p h hQ hN hS hBp hP hPQ hW
  have hsr : (S:ℝ) = Q^r.a := by simpa only [Params.a, hd] using hS
  have hbr : B = Q^r.b := by simpa only [Params.b, Params.a, hd] using hBp
  have hnr : (J.card:ℝ) = Q^(r.ν-r.u) := by simpa only [Params.ν, hw, hu] using hN
  have hgr : 2^629 < Q^r.gap := by simpa only [Params.gap, hu, hw] using hgap
  have hfp : 0 < (P/Q)^2 + energy I (bin X M t) M / (B*S) := add_pos_of_nonneg_of_pos (sq_nonneg _) (div_pos h.pos (by positivity))
  rw [← hu] at hμ
  obtain ⟨hlarge, hbudget⟩ := budget_of_weight r he hpi hxi hQ hgr hnr hsr hbr
    h.pos hfp hr hμ hF
  obtain ⟨st, hst, hne, hv, hD, R, hR⟩ := select_retained hm hs hMS hb hq hP hBM hJ
    (TablePower.PS_div_Q_le_S p hQ hS hPQ) h ht hlarge
  exact ⟨r, st, R, hu, hw, hd, he, hpi, hxi, hst, hne, hR, hbudget hv hD⟩

end HXMS19.LiftGraph
end

/- Goldbach19.RichDenDelete -/
section
namespace HXMS19.RichDen

open Finset
open scoped Classical

variable {V : Type*} {X T : Finset V} {α : V → ℝ} {S A Y G L : ℝ} {q h : ℤ}

def RowCap (X : Finset V) (α : V → ℝ) (A Y G : ℝ) : Prop :=
  ∀ T ⊆ X, ∀ q : ℤ, 0 < q → ∀ L : ℝ, 0 ≤ L → 2 * L < Y →
    (∀ y ∈ T, ∃ h : ℤ, W A (α y) q h ≤ L) → (T.card : ℝ) ≤ G * L

theorem rowCap_of_folded {p r : ℕ} {J : Finset ℕ} {X : Finset (ℕ × ℕ)}
    {angle : ℕ → ℝ} {lift : ℕ × ℕ → ℝ}
    (hY : 0 < Y) (hG : 0 ≤ G) (hA : Y * r ≤ A) (hr : 0 < r) (hpr : (p : ℝ) ≤ 2 * r)
    (hfold : Folded J angle Y G)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 1 / Y ≤ |angle i - angle j - round (angle i - angle j)|)
    (hsub : X ⊆ J ×ˢ J)
    (hl : ∀ x ∈ X, |angle x.1 - r * lift x - round (angle x.1 - r * lift x)| ≤
      1 / (2 * 1024 * Y))
    (ht : ∀ x ∈ X, |angle x.2 - p * lift x - round (angle x.2 - p * lift x)| ≤
      1 / (2 * 1024 * Y)) : RowCap X lift A Y G := by
  intro T hT q hq L hL hLY hw
  exact (card_vertices hY hG hA hr hpr hL hLY hfold hsep (hT.trans hsub)
    (fun x hx => hl x (hT hx)) (fun x hx => ht x (hT hx)) hq hw).trans
      (half_le_self (mul_nonneg hG hL))

noncomputable def largePrimes (S : ℝ) (q : ℤ) : Finset ℕ :=
  q.natAbs.primeFactors.filter fun p : ℕ => S ≤ (p : ℝ)

theorem card_largePrimes (hS : 1 ≤ S) (hq : 0 < q) (hqS : (q : ℝ) < S ^ 4) :
    (largePrimes S q).card ≤ 3 := by
  let R := largePrimes S q
  have hp : 0 < q.natAbs := Int.natAbs_pos.mpr hq.ne'
  have hd : (∏ p ∈ R, p) ∣ q.natAbs :=
    (prod_dvd_prod_of_subset R q.natAbs.primeFactors id (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd _)
  by_contra! h
  have h4 : 4 ≤ R.card := h
  apply hqS.not_ge
  calc
    S ^ 4 ≤ S ^ R.card := pow_le_pow_right₀ hS h4
    _ = ∏ _p ∈ R, S := (prod_const _).symm
    _ ≤ ∏ p ∈ R, (p : ℝ) := prod_le_prod₀ (fun _ _ => zero_le_one.trans hS)
      (fun _ h => (mem_filter.mp h).2)
    _ ≤ (q.natAbs : ℝ) := by rw [← Nat.cast_prod]; exact Nat.cast_le.mpr (Nat.le_of_dvd hp hd)
    _ = (q : ℝ) := by rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hq]

theorem large_factor {a b : ℕ} {U z j : ℤ} (hq : 0 < q) (hn : ¬ IsCoprime h q)
    (hprim : ∃ l m n : ℤ, l * q + m * h + n * z = 1)
    (he : U * h - (a : ℤ) * b * z = q * j)
    (ha : a.Prime) (hb : b.Prime) (hsa : S ≤ a) (hsb : S ≤ b) :
    ∃ p ∈ largePrimes S q, (p : ℤ) ∣ h := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd
    (mt Int.isCoprime_iff_gcd_eq_one.mpr hn)
  have hph := hd.trans (Int.gcd_dvd_natAbs_left _ _)
  have hpq := hd.trans (Int.gcd_dvd_natAbs_right _ _)
  have hpz := PathArithmetic.unreduced_dvd hprim (Int.natCast_dvd.mpr hpq)
    (Int.natCast_dvd.mpr hph) he
  have hab : p ∣ a * b := by exact_mod_cast hpz
  refine ⟨p, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hp, hpq, (Int.natAbs_pos.mpr hq.ne').ne'⟩, ?_⟩, Int.natCast_dvd.mpr hph⟩
  rcases hp.dvd_mul.mp hab with hpa | hpb
  · rwa [(Nat.prime_dvd_prime_iff_eq hp ha).mp hpa]
  · rwa [(Nat.prime_dvd_prime_iff_eq hp hb).mp hpb]

private theorem divide_weight {p : ℤ} (hp : 0 < p) (hpq : p ∣ q) (hph : p ∣ h)
    {a : ℝ} (hw : W A a q h ≤ L) : W A a (q / p) (h / p) ≤ L / p := by
  rw [le_div_iff₀ (show 0 < (p : ℝ) by exact_mod_cast hp), ← W_mul _ _ _ _ hp,
    Int.ediv_mul_cancel hpq, Int.ediv_mul_cancel hph]
  exact hw

theorem card_unreduced (cap : RowCap X α A Y G) (hS : 1 ≤ S) (hG : 0 ≤ G)
    (hq : 0 < q) (hqS : (q : ℝ) < S ^ 4) (hL : 0 ≤ L) (hLY : 2 * L < Y)
    (hT : T ⊆ X)
    (hw : ∀ y ∈ T, ∃ h : ℤ, W A (α y) q h ≤ L ∧ ∃ p ∈ largePrimes S q, (p : ℤ) ∣ h) :
    (T.card : ℝ) ≤ 3 * G * L / S := by
  have hs := zero_lt_one.trans_le hS
  let R := largePrimes S q
  let U (p : ℕ) := T.filter fun y => ∃ u : ℤ, W A (α y) (q / p) u ≤ L / S
  have hsub : T ⊆ R.biUnion U := by
    intro y hy
    obtain ⟨h, hh, p, hp, hph⟩ := hw y hy
    obtain ⟨hpr, hps⟩ := mem_filter.mp hp
    obtain ⟨hp', hpq, _⟩ := Nat.mem_primeFactors.mp hpr
    have hp0 : 0 < (p : ℤ) := by exact_mod_cast hp'.pos
    have hh' := divide_weight hp0 (Int.natCast_dvd.mpr hpq) hph hh
    rw [Int.cast_natCast] at hh'
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hy, h / (p : ℤ),
      hh'.trans (div_le_div_of_nonneg_left hL hs hps)⟩⟩
  have hb (p : ℕ) (hp : p ∈ R) : ((U p).card : ℝ) ≤ G * (L / S) := by
    obtain ⟨hp', hpq, _⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
    have hp0 : 0 < (p : ℤ) := by exact_mod_cast hp'.pos
    have hq' : 0 < q / (p : ℤ) := by
      apply (mul_lt_mul_iff_left₀ hp0).mp
      rw [zero_mul, Int.ediv_mul_cancel (Int.natCast_dvd.mpr hpq)]
      exact hq
    exact cap _ ((filter_subset _ _).trans hT) _ hq' _ (by positivity)
      ((mul_le_mul_of_nonneg_left (div_le_self hL hS) (by norm_num : (0 : ℝ) ≤ 2)).trans_lt hLY)
      (fun _ hy => (mem_filter.mp hy).2)
  calc
    (T.card : ℝ) ≤ ∑ p ∈ R, ((U p).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _p ∈ R, G * (L / S) := sum_le_sum hb
    _ = (R.card : ℝ) * (G * (L / S)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 3 * (G * (L / S)) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_largePrimes hS hq hqS) (by positivity)
    _ = _ := by ring

end HXMS19.RichDen
end

/- Goldbach19.RichLedger -/
section
namespace HXMS19.Rich.RichGraph

open Finset GraphBounds RichPair
open scoped Classical

variable {V : Type*} {g : RichGraph V} {P : Finset (Route V)} {e : V × V}

private theorem large_prime {x y q u j : ℤ} {a b : ℕ} (hq : 0 < q)
    (hp : RichPlane.Primitive q x y) (ha : RichLift.Label g.S a) (hb : RichLift.Label g.S b)
    (he : u * x - (a : ℤ) * b * y = q * j) (hn : ¬ IsCoprime x q) : g.badPrime q x := by
  obtain ⟨p, hmem, hd⟩ := RichDen.large_factor hq hn hp he ha.prime hb.prime ha.lower hb.lower
  obtain ⟨hr, hs⟩ := mem_filter.mp hmem
  obtain ⟨hp', hq', _⟩ := Nat.mem_primeFactors.mp hr
  exact ⟨p, hp', hs, Int.natCast_dvd.mpr hq', hd⟩

private theorem endpoint_budget {m w : ℝ} (hm : g.K ≤ m) (hw : 0 < w)
    (hb : m * w ≤ 512 * g.S ^ 4) : w ≤ g.F ∧ m * w ≤ 2 ^ 22 * g.S ^ 4 := by
  have hh : m * w ≤ 2 ^ 22 * g.S ^ 4 :=
    hb.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  refine ⟨?_, hh⟩
  rw [g.budget, ← mul_div_assoc]
  apply (le_div_iff₀ g.kpos).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hm hw.le).trans hh

theorem fiber_ends (P : Finset (Route V)) (p : Route V) :
    fiber P (ends p) = sameEnds P p := by
  ext r
  simp only [fiber, sameEnds, ends, mem_filter, Prod.mk.injEq, eq_comm (a := r.x),
    eq_comm (a := r.y)]

private structure Certified (g : RichGraph V) (P : Finset (Route V)) (e : V × V) (d : Plane) : Prop where
  qpos : 0 < d.q
  plane : ∀ p ∈ fiber P e, (products p).1 * d.x - (products p).2 * d.y = d.q * g.J p
  left : g.w e.1 d.q d.x ≤ g.F ∧ mass P e * g.w e.1 d.q d.x ≤ 2 ^ 22 * g.S ^ 4
  right : g.w e.2 d.q d.y ≤ g.F ∧ mass P e * g.w e.2 d.q d.y ≤ 2 ^ 22 * g.S ^ 4
  compare : g.w e.1 d.q d.x ≤ 49 * g.w e.2 d.q d.y ∧ g.w e.2 d.q d.y ≤ 49 * g.w e.1 d.q d.x
  xbad : ¬ IsCoprime d.x d.q → g.badPrime d.q d.x
  ybad : ¬ IsCoprime d.y d.q → g.badPrime d.q d.y

private theorem certify (h : g.Selected P) (he : e ∈ pairs P) :
    ∃ d : Plane, Certified g P e d := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp he
  let T := fiber P (ends p)
  have hr (r) (hr : r ∈ T) := h.row r (mem_filter.mp hr).1
  have hs (r) (hr : r ∈ T) := h.sep r (mem_filter.mp hr).1
  have hxy (r) (hr : r ∈ T) : r.x = p.x ∧ r.y = p.y := Prod.mk.inj (mem_filter.mp hr).2
  have hmul : T.card ≤ 4 * (T.image products).card := g.four hr hs
    (fun r h₁ s h₂ => (hxy r h₁).1.trans (hxy s h₂).1.symm)
    (fun r h₁ s h₂ => (hxy r h₁).2.trans (hxy s h₂).2.symm)
  have hm : g.K ≤ (T.card : ℝ) := by rw [show T = _ from fiber_ends P p]; exact h.many p hp
  have h8 : 8 ≤ T.card := by exact_mod_cast (show (8 : ℝ) ≤ T.card by linarith [g.rich])
  let U (r : Route V) := (products r).1
  let W (r : Route V) := (products r).2
  have hu : ∀ r ∈ T, g.S ^ 2 ≤ (U r : ℝ) ∧ (U r : ℝ) < 4 * g.S ^ 2 := by
    intro r ht
    have a := (g.edge (hr r ht).1).1
    have b := (g.edge (hr r ht).2.2.1).1
    simpa only [U, products, Int.cast_mul, Int.cast_natCast] using RichLift.label_product g.spos a b
  have hv : ∀ r ∈ T, g.S ^ 2 ≤ (W r : ℝ) ∧ (W r : ℝ) < 4 * g.S ^ 2 := by
    intro r ht
    have a := (g.edge (hr r ht).1).2.1
    have b := (g.edge (hr r ht).2.2.1).2.1
    simpa only [W, products, Int.cast_mul, Int.cast_natCast] using RichLift.label_product g.spos a b
  have hprim : ∀ r ∈ T, IsCoprime (U r) (W r) := by
    intro r ht
    obtain ⟨s, t, _⟩ := g.edge (hr r ht).1
    obtain ⟨l, f, _⟩ := g.edge (hr r ht).2.2.1
    obtain ⟨a, b, c, d⟩ := hs r ht
    exact PathArithmetic.primitive_of_primes s.prime l.prime t.prime f.prime a c d b
  have herr : ∀ r ∈ T, |(U r : ℝ) * g.α p.x - W r * g.α p.y - g.J r| ≤ 12 / (1024 * g.B) := by
    intro r ht
    obtain ⟨_, t, _, _, h₁⟩ := g.edge (hr r ht).1
    obtain ⟨l, _, _, _, h₂⟩ := g.edge (hr r ht).2.2.1
    rw [← (hxy r ht).1, ← (hxy r ht).2]
    exact RichLift.path_error g.scales t l h₁ h₂
  obtain ⟨q, x, y, hq, hpr, hpl, wx, wy, hxy', hyx'⟩ := RichPlane.rich_plane g.spos
    g.scales.bpos (g.scales.fourth g.fine) g.apos.le g.upper hu hv hprim herr h8 hmul
  have hx : 0 < RichPair.W g.A (g.α p.x) q x := W_pos hq
  have hy : 0 < RichPair.W g.A (g.α p.y) q y := W_pos hq
  obtain ⟨s, t, _⟩ := g.edge (h.row p hp).1
  obtain ⟨l, f, _⟩ := g.edge (h.row p hp).2.2.1
  have he := hpl p (mem_filter.mpr ⟨hp, rfl⟩)
  refine ⟨⟨q, x, y⟩, hq, hpl, endpoint_budget hm hx wx, endpoint_budget hm hy wy,
    ⟨hxy'.trans (mul_le_mul_of_nonneg_right (by norm_num) hy.le),
      hyx'.trans (mul_le_mul_of_nonneg_right (by norm_num) hx.le)⟩,
    large_prime hq hpr t f he, ?_⟩
  have hpr' : RichPlane.Primitive q y x := by
    obtain ⟨a, b, c, h⟩ := hpr
    exact ⟨a, c, b, by linear_combination h⟩
  have he' : W p * y - U p * x = q * (-g.J p) := by linear_combination -he
  exact large_prime hq hpr' s l he'

theorem Selected.ledger (h : g.Selected P) :
    ∃ n : V × V → Plane, g.Ledger (pairs P) (mass P) n ∧ g.realizes P n := by
  choose! n hn using fun e he => certify h (e := e) he
  refine ⟨n, ⟨?_, fun e he => (hn e he).qpos, fun _ _ => Nat.cast_nonneg _,
    fun e he => (hn e he).left, fun e he => (hn e he).right, fun e he => (hn e he).compare,
    fun e he => (hn e he).xbad, fun e he => (hn e he).ybad⟩, ?_⟩
  · intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact ⟨(h.mem p hp).1, (h.mem p hp).2.2⟩
  · intro p hp
    exact (hn (ends p) (mem_image_of_mem ends hp)).plane p (mem_filter.mpr ⟨hp, rfl⟩)

end HXMS19.Rich.RichGraph
end
