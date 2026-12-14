import Conjectures.Goldbach.Hx1454Exceptions.Part020
import Conjectures.Goldbach.Hx1454Exceptions.Part028
import Conjectures.Goldbach.Hx1454Exceptions.Part032
import Conjectures.Goldbach.Hx1454Exceptions.Part037
import Conjectures.Goldbach.Hx1454Exceptions.Part039
import Conjectures.Goldbach.Hx1454Exceptions.Part042

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.RowPower -/
section
namespace HXEX19.RowPower

open EndpointPowers

theorem row_bound (p : Params) {Q S G Z F A D E : ℝ} (hQ : 1 < Q)
    (hS : S = Q^p.a) (hG : G = Q^(-p.g)) (hZ : 0 < Z) (hZu : Z ≤ 2^90 * Q^p.zStar)
    (hF : F = 2^22 * Z) (hA : Q^(2 + p.a) ≤ A) (hD : Q^(2*p.a - p.H) / 2^44 ≤ D)
    (hE : 0 < E)
    (hrow : E * D / 8 ≤ 2^38 * S^2 * Real.sqrt (G * Z) * E *
      (Real.sqrt (13 / S^3) + 4 * (13 * F) ^ (3/2 : ℝ) / (S * A))) :
    1 / 8 ≤ 2^129 * Q^(p.rankOne p.zStar (3*p.a)) + 2^303 * Q^p.sharp := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  have hs : 0 < S := hS.symm ▸ Real.rpow_pos_of_pos hq p.a
  have ha : 0 < A := (Real.rpow_pos_of_pos hq _).trans_le hA
  obtain ⟨hroot, hpow⟩ := roots_bound (g := p.g) hQ hZ hZu
  have hcap := add_le_add (rank_bound p hQ hS) (sharp_bound p hQ hS hA)
  rw [← mul_add, ← add_mul] at hcap
  apply le_of_mul_le_mul_right _ (show 0 < Q^(2*p.a - p.H) / 2^44 by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left hD (by norm_num : (0 : ℝ) ≤ 1 / 8)) ?_
  apply le_of_mul_le_mul_right _ hE
  rw [show 1 / 8 * D * E = E * D / 8 by ring]
  rw [hG, hF] at hrow
  refine hrow.trans ?_
  rw [mul_right_comm _ E]
  apply mul_le_mul_of_nonneg_right _ hE.le
  refine le_trans ?_ hcap
  exact mul_le_mul (mul_le_mul_of_nonneg_left hroot (by positivity))
    (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by norm_num)) (mul_pos hs ha).le))
    (by positivity) (by positivity)

end HXEX19.RowPower
end

/- Goldbach19.ActualRetained -/
section
namespace HXEX19.Actual

open EndpointPowers Finset LiftGraph Sample

variable {X S M : ℕ} {ψ : ℝ → ℝ} {δ V P Q W : ℝ} {t : AddCircle (1 : ℝ)}
  {J : Finset ℕ} {I : Finset (ℕ × ℕ)} {p : Params}

set_option maxRecDepth 16384 in
theorem retained_row (hx : 0 < X) (hb : ArcChoice.Block ψ X δ t J V P)
    (hc : ArcChoice.Critical X δ t J V P)
    (hs : FiniteScales p Q S J.card (V ^ 2 / (4 * (X : ℝ) ^ (δ / 4))) P)
    (hX : Q ^ 2 = 4 * (X : ℝ)) (hM : M = ⌈1024 * (4 * (X : ℝ) / S)⌉₊)
    (hW : 2 ^ 227 * (J.card : ℝ) * S ^ 2 * Q ^ (-p.u) ≤ W)
    (hi : TablePower.Retained J S M (bin X M t) (P * S / Q) W I)
    (ht : TwoCells I (bin X M t)) :
    ∃ r : Params, FiniteScales r Q S J.card (V ^ 2 / (4 * (X : ℝ) ^ (δ / 4))) P ∧
      1 / 8 ≤ 2 ^ 129 * Q ^ (r.rankOne r.zStar (3 * r.a)) + 2 ^ 303 * Q ^ r.sharp := by
  obtain ⟨r, st, R, hu, hw, hd, he, hpi, hxi, hst, hne, hr, hbud⟩ :=
    retained_graph p hs.base hs.gap hX hs.width hs.count (zero_le_one.trans hb.2.2.1)
      hs.upper hM hW hi ht
  have hs' := transfer hs hu hw hd he hpi hxi
  obtain ⟨g, hsel, hE, hS, _, hG, hP, hA, hD, hZ, _⟩ :=
    of_budget hx hb hc hs' hX hM hi.sub hst hne hr hbud
  have hrow := hsel.bounds_of_scale r hs'.base hs'.gap hS hG hP hZ hA hD
  exact ⟨r, hs', RowPower.row_bound r hs'.base hS hG g.zpos hZ g.budget hA hD hE hrow⟩

end HXEX19.Actual
end

/- Goldbach19.RowContradiction -/
section
namespace HXEX19.EndpointPowers

set_option maxRecDepth 16384 in
theorem Params.cubic_rank (p : Params) :
    p.rankOne p.zStar (3*p.a) ≤ -1/20 - 2*p.w := by
  unfold Params.rankOne Params.a Params.g
  linarith only [p.H_bounds.1,p.H_bounds.2,p.z_bounds.2.1,p.dlo]

set_option maxRecDepth 16384 in
theorem Params.row_small (p : Params) {Q : ℝ} (hQ : 1 < Q)
    (hgap : (2:ℝ)^629 < Q^p.gap) :
    2^129 * Q^(p.rankOne p.zStar (3*p.a)) + 2^303 * Q^p.sharp < 1/8 := by
  have hq := zero_lt_one.trans hQ
  have h1 : p.rankOne p.zStar (3*p.a) + p.gap ≤ 0 := by
    unfold Params.gap
    linarith only [p.cubic_rank,p.hu,p.hw]
  have h2 : p.sharp + p.gap ≤ 0 := by
    have h := p.sharp_bound.2
    unfold Params.gap at h ⊢
    linarith only [p.budget,h]
  have hr {e : ℝ} (he : e + p.gap ≤ 0) : Q^e * Q^p.gap ≤ 1 := by
    rw [← Real.rpow_add hq]
    exact Real.rpow_le_one_of_one_le_of_nonpos hQ.le he
  apply lt_of_mul_lt_mul_right _ (Real.rpow_pos_of_pos hq p.gap).le
  rw [add_mul,mul_assoc,mul_assoc (2^303:ℝ)]
  apply lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left (hr h1) (by positivity))
    (mul_le_mul_of_nonneg_left (hr h2) (by positivity)))
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left hgap (by norm_num : (0:ℝ) < 1/8))
  rw [mul_one,mul_one]
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 129 ≤ 303 by decide)
  calc
    _ ≤ (2:ℝ)^303 + 2^303 := add_le_add h le_rfl
    _ = (1/8:ℝ)*2^307 := by
      rw [show (2:ℝ)^307 = 2^303*2^4 from pow_add _ 303 4,← two_mul,mul_left_comm]
      norm_num [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by decide)) (by norm_num)

end HXEX19.EndpointPowers
end

/- Goldbach19.FiveTheorem -/
section
namespace HXEX19.Boxes

open ExtendedModel ArcChoice AddCircle Finset EndpointPowers

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j S : ℕ} {δ V P Q T D : ℝ} {J : Finset ℕ}
  {t : AddCircle (1:ℝ)} {s : Shape (4*X) j}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem no_dense_table {p : Params} (hx : 0 < X) (hb : Block ψ X δ t J V P)
    (hc : Critical X δ t J V P) (hQ : Q = Real.sqrt (4*(X:ℝ)))
    (h : FiniteScales p Q S J.card (normalized X δ V) P) :
    let K := ⌈1024*(4*(X:ℝ)/S)⌉₊
    Sample.energy (Sample.table J S) (Sample.bin X K t) K <
      2^227*(J.card:ℝ)*(S:ℝ)^2*Q^(-p.u) := by
  intro K
  apply lt_of_not_ge
  intro hW
  have hK : K = ⌈1024*(4*(X:ℝ)/S)⌉₊ := rfl
  have hX : Q^2 = 4*(X:ℝ) := by rw [hQ,Real.sq_sqrt (by positivity)]
  obtain ⟨I,hi,ht⟩ := TrimJoin.retained h hx hb hc hQ hK hW
  obtain ⟨r,hs,hlow⟩ := Actual.retained_row hx hb hc h hX hK hW hi ht
  exact (r.row_small hs.base hs.gap).not_ge hlow

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem five_bound (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hd : 0 < δ)
    (h : SliceBudget X δ T D) (hb : FiveBlock ψ X δ t J V P j s) :
    (J.card:ℝ)*V^4 ≤ (X:ℝ)*(X:ℝ)^(19/8+δ) := by
  apply le_of_not_gt
  intro he
  obtain ⟨S,p,hp,henergy⟩ := excess_table hψ hm hd h hb he
  have b := hb.narrow.flat.product
  exact (no_dense_table h.pos b.block b.critical rfl hp).not_ge henergy

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem five_count (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0)) (hd : 0 < δ) :
    FiveCount ψ δ := by
  obtain ⟨N,hN⟩ := slice_budget hd
  refine ⟨1/4,by norm_num,N,?_⟩
  intro X hX t J V P j s hb
  obtain ⟨D,h⟩ := hN X hX
  exact (five_bound hψ hm hd h hb).trans_eq (by ring)

end HXEX19.Boxes
end
