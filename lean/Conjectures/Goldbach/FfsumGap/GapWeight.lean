import Conjectures.Goldbach.FfsumGap.GapCentered

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/


/- Source Part64AxisOneCovariance -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a Part63
open scoped Classical
noncomputable section
noncomputable local instance AxisOneCovariancefintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance AxisOneCovariancefintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {r a m k J l : ℕ} {p t Δ s Q h : K[X]}

set_option maxHeartbeats 4000000 in
theorem axisOne_matched_rebased
    (hp : IsMonicOfDegree p r) (ht : IsMonicOfDegree t r)
    (hsp : Squarefree p) (hst : Squarefree t) (hΔ : axisDet p t ≠ 0)
    (hr : 0 < r) (hm : r+2*m = a+phase) (hk : r+a = 2*k+phase) :
    ∃ base : degreeLT K (r-phase) → MonicDegK K a,
      ∃ e : degreeLT K (r-phase) × degreeLT K m × degreeLT K m ≃ MonicDegK K a,
      ∃ row col : degreeLT K (r-phase) × degreeLT K m ≃ MonicDegK K k,
      ∀ i u v,
        axisD p ((e (i,u,v)).val+reb K a) = (row (i,u)).val ∧
        axisD t ((e (i,u,v)).val+reb K a) = (col (i,v)).val ∧
        (row (i,u)).val = axisD p ((base i).val+reb K a)+axisDet p t*u.val ∧
        (col (i,v)).val = axisD t ((base i).val+reb K a)+axisDet p t*v.val := by
  rcases phase_cases with hx|hx
  · rw [hx]
    simp only [reb,hx,Nat.sub_zero,ite_true]
    exact Part64.axisOne_matched_rebased hp ht hsp hst hΔ (by omega) (by omega)
  · rw [hx]
    simp only [reb,hx,one_ne_zero,ite_false,add_zero]
    obtain ⟨base,e,row,col,H⟩ := axisD_matched_projections (m:=m) (a:=a) (k:=k)
      hp ht hsp hst hΔ hr (by omega) (by omega)
    exact ⟨base,e,row,col,fun i u v => (H i u v).2⟩

set_option maxHeartbeats 4000000 in
private theorem axis_pair_energy_normalize {I : Type*} [Fintype I]
    (R : I × degreeLT K m ≃ MonicDegK K k) (f : K[X] → ℂ) :
    (∑ i : I, ‖∑ z : degreeLT K m, f (R (i,z)).val‖^2) =
      (qK K:ℝ)^(2*m) * ∑ i : I,
        ‖(∑ z : degreeLT K m, f (R (i,z)).val) / (qK K:ℂ)^m‖^2 := by
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos (α := K))
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [norm_div, norm_pow, Complex.norm_natCast, div_pow, mul_comm 2 m, pow_mul,
    mul_div_cancel₀ _ (pow_pos (pow_pos hq m) _).ne']

set_option maxHeartbeats 4000000 in
private theorem axis_pair_scalar {U V : Type*} [Fintype U] [Fintype V] (a : U → ℂ) (b : V → ℂ) :
    2 * (∑ u, ∑ v, (a u * star (b v)).re) ≤ ‖∑ u, a u‖^2 + ‖∑ v, b v‖^2 := by
  have h (z w : ℂ) : 2*(z*star w).re ≤ ‖z‖^2+‖w‖^2 := by
    have hr := Complex.re_le_norm (z*star w)
    rw [norm_mul,norm_star] at hr
    nlinarith only [hr,sq_nonneg (‖z‖-‖w‖)]
  have he : (∑ u, ∑ v, (a u*star (b v)).re) =
      ((∑ u, a u)*star (∑ v, b v)).re := by
    rw [star_sum, sum_mul_sum, Complex.re_sum]
    simp_rw [Complex.re_sum]
  rw [he]
  exact h _ _

set_option maxHeartbeats 4000000 in
theorem axisOne_pair_covariance
    (hp : IsMonicOfDegree p r) (ht : IsMonicOfDegree t r)
    (hsp : Squarefree p) (hst : Squarefree t) (hΔ : axisDet p t ≠ 0)
    (hr : 0 < r) (hm : r+2*m = a+phase) (hk : r+a = 2*k+phase)
    (f g : K[X] → ℂ)
    (R S : degreeLT K (r-phase) × degreeLT K m ≃ MonicDegK K k)
    (hR : ∀ i z, (R (i,z)).val = (R (i,0)).val + axisDet p t*z.val)
    (hS : ∀ i z, (S (i,z)).val = (S (i,0)).val + axisDet p t*z.val) :
    2 * (∑ F : MonicDegK K a, (f (axisD p (F.val+reb K a)) * star (g (axisD t (F.val+reb K a)))).re) ≤
      (qK K:ℝ)^(2*m) *
        ((∑ i, ‖(∑ z, f (R (i,z)).val) / (qK K:ℂ)^m‖^2) +
         (∑ i, ‖(∑ z, g (S (i,z)).val) / (qK K:ℂ)^m‖^2)) := by
  obtain ⟨base,e,row,col,he⟩ := axisOne_matched_rebased hp ht hsp hst hΔ hr hm hk
  have hrw : ∀ i z, (row (i,z)).val = (row (i,0)).val + axisDet p t*z.val := by
    intro i z
    rw [(he i z 0).2.2.1, (he i 0 0).2.2.1]
    simp
  have hcl : ∀ i z, (col (i,z)).val = (col (i,0)).val + axisDet p t*z.val := by
    intro i z
    rw [(he i 0 z).2.2.2, (he i 0 0).2.2.2]
    simp
  rw [mul_add, ← axis_pair_energy_normalize R f, ← axis_pair_energy_normalize S g,
    compact_axis_row_energy_eq R row hR hrw f, compact_axis_row_energy_eq S col hS hcl g,
    ← e.sum_comp (fun F => (f (axisD p (F.val+reb K a)) * star (g (axisD t (F.val+reb K a)))).re),
    Fintype.sum_prod_type, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Fintype.sum_prod_type]
  simp_rw [fun u v => (he i u v).1, fun u v => (he i u v).2.1]
  exact axis_pair_scalar (fun z => f (row (i,z)).val) (fun z => g (col (i,z)).val)

set_option maxHeartbeats 4000000 in
private def compactReverse (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r)
    (b : CompactTriple Δ.val r) : CompactTriple Δ.val r :=
  if hi : b ∈ compactTriples s Q h l Δ then
    (⟨(b.1.val.2,b.1.val.1),b.1.property.2.2.1,(compactTriples_mem.mp hi).prime,
      b.1.property.1,(axisDet_symm _ _).trans b.1.property.2.2.2⟩,b.2)
  else b

set_option maxHeartbeats 4000000 in
private theorem compactReverse_spec {Δ : degreeLT K r} {b : CompactTriple Δ.val r}
    (hb : b ∈ compactTriples s Q h l Δ) :
    compactReverse s Q h l Δ b ∈ compactTriples s Q h l Δ ∧
      (compactReverse s Q h l Δ b).1.val = (b.1.val.2,b.1.val.1) ∧
      (compactReverse s Q h l Δ b).2 = b.2 := by
  have h' := compactTriples_mem.mp hb
  rw [compactReverse,dite_eq_left hb]
  exact ⟨compactTriples_mem.mpr ⟨h'.monic,h'.nonzero,b.1.property.2.1,
    h'.distinct.symm,h'.good₂,h'.good₁,h'.cop₂,h'.cop₁,h'.lift,h'.target⟩,rfl,rfl⟩

set_option maxHeartbeats 4000000 in
private theorem compactReverse_sum (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r)
    (f : CompactTriple Δ.val r → ℝ) :
    (∑ b ∈ compactTriples s Q h l Δ, f (compactReverse s Q h l Δ b)) =
    ∑ b ∈ compactTriples s Q h l Δ, f b := by
  have inv (b) (hb : b ∈ compactTriples s Q h l Δ) :
      compactReverse s Q h l Δ (compactReverse s Q h l Δ b) = b := by
    obtain ⟨hb',hx,hy⟩ := compactReverse_spec hb
    obtain ⟨_,hx',hy'⟩ := compactReverse_spec hb'
    exact Prod.ext (Subtype.ext (hx'.trans (by rw [hx]))) (hy'.trans hy)
  exact sum_bij' (fun b _ => compactReverse s Q h l Δ b)
    (fun b _ => compactReverse s Q h l Δ b)
    (fun _ hb => (compactReverse_spec hb).1) (fun _ hb => (compactReverse_spec hb).1)
    inv inv (fun _ _ => rfl)

set_option maxHeartbeats 4000000 in
def axisOneCenteredValue (ρ : Fin J → ℕ) (s Q h : K[X]) (a : ℕ)
    (M π U : K[X]) : ℂ :=
  axisDivisorCount ρ (s^2*Q) (longConductor π s Q (axisOneRebasedOffset s Q h M a) U) -
    compactWitnessDensity ρ (s^2*Q)

set_option maxHeartbeats 4000000 in
theorem axisOne_centered_value_eq (ρ : Fin J → ℕ) (s Q h : K[X]) (a : ℕ) (M π F : K[X]) :
    axisOneCenteredValue ρ s Q h a M π (axisD π (F+reb K a)) =
      compactAxisCenteredValue ρ s Q h M π (axisD π F) := by
  unfold axisOneCenteredValue compactAxisCenteredValue compactAxisValue
  rw [axisOne_rebased_conductor,longConductor_eq_axisD]

set_option maxHeartbeats 4000000 in
private theorem compact_center_transpose (row : AxisOneRows K r k m) (ρ : Fin J → ℕ)
    (Δ : degreeLT K r) (b : CompactTriple Δ.val r) (i : degreeLT K (r-phase)) :
    (∑ z : degreeLT K m, axisOneCenteredValue ρ s Q h (2*k+phase-r) b.2 b.1.val.1
        (row Δ b.1 (i,z)).val) / (qK K:ℂ)^m =
      axisOneCompactOriginalError s Q h row ρ Δ (b.1,b.2,i) := by
  unfold axisOneCenteredValue
  rw [sum_sub_distrib,sum_const,card_univ,card_degreeLTK,nsmul_eq_mul,Nat.cast_pow,
    sub_div,mul_div_cancel_left₀ _ (pow_ne_zero _ (by
      exact_mod_cast (Fintype.card_pos (α := K)).ne'))]
  rfl

set_option maxHeartbeats 4000000 in
def axisOneRowCost (row : AxisOneRows K r k m) (ρ : Fin J → ℕ)
    (s Q h : K[X]) (Δ : degreeLT K r) (b : CompactTriple Δ.val r) : ℝ :=
  ∑ i : degreeLT K (r-phase), ‖axisOneCompactOriginalError s Q h row ρ Δ (b.1,b.2,i)‖^2

set_option maxHeartbeats 4000000 in
private theorem compact_offdiag_pair
    (row : AxisOneRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hr : 0 < r) (hm : r+2*m = a+phase) (hk : r+a = 2*k+phase)
    {Δ : degreeLT K r} {b : CompactTriple Δ.val r}
    (hb : b ∈ compactTriples s Q h l Δ) :
    2 * compactOffDiag ρ s Q h a b.2 b.1.val.1 b.1.val.2 ≤
      (qK K:ℝ)^(2*m) * (axisOneRowCost row ρ s Q h Δ b +
        axisOneRowCost row ρ s Q h Δ (compactReverse s Q h l Δ b)) := by
  have hs := compactTriples_mem.mp hb
  obtain ⟨_,hx,hy⟩ := compactReverse_spec hb
  obtain ⟨hp,hi,ht,hΔ⟩ := b.1.property
  let c := compactReverse s Q h l Δ b
  have hπ : c.1.val.1 = b.1.val.2 := congrArg Prod.fst hx
  have hbnd := axisOne_pair_covariance hp ht hi.squarefree hs.prime.squarefree
    (hΔ.trans_ne hs.nonzero) hr hm hk
    (axisOneCenteredValue ρ s Q h (2*k+phase-r) b.2 b.1.val.1)
    (axisOneCenteredValue ρ s Q h (2*k+phase-r) b.2 b.1.val.2)
    (row Δ b.1) (row Δ c.1)
    (fun i z => by rw [hΔ]; exact hrow Δ hs.nonzero b.1 i z)
    (fun i z => by rw [hΔ]; exact hrow Δ hs.nonzero c.1 i z)
  have hL : 2*compactOffDiag ρ s Q h a b.2 b.1.val.1 b.1.val.2 =
      2*(∑ F : MonicDegK K a,
        (axisOneCenteredValue ρ s Q h (2*k+phase-r) b.2 b.1.val.1 (axisD b.1.val.1 (F.val+reb K a)) *
          star (axisOneCenteredValue ρ s Q h (2*k+phase-r) b.2 b.1.val.2 (axisD b.1.val.2 (F.val+reb K a)))).re) := by
    unfold compactOffDiag
    simp only [show 2*k+phase-r=a by omega,axisOne_centered_value_eq]
  rw [hL]
  refine hbnd.trans_eq (congrArg (fun x => (qK K:ℝ)^(2*m)*x) (congrArg₂ (·+·) ?_ ?_))
  · exact sum_congr rfl fun i _ => congrArg (fun x : ℂ => ‖x‖^2)
      (compact_center_transpose row ρ Δ b i)
  · refine sum_congr rfl fun i _ => congrArg (fun x : ℂ => ‖x‖^2) ?_
    refine Eq.trans ?_ (compact_center_transpose row ρ Δ c i)
    change c.2 = b.2 at hy
    rw [hπ,hy]

set_option maxHeartbeats 4000000 in
theorem axisOne_exchange_cost
    (row : AxisOneRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hr : 0 < r) (hm : r+2*m = a+phase) (hk : r+a = 2*k+phase)
    (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r) :
    (∑ b ∈ compactTriples s Q h l Δ, compactOffDiag ρ s Q h a b.2 b.1.val.1 b.1.val.2) ≤
      (qK K:ℝ)^(2*m) * ∑ i ∈ axisOneCompactAllLabels s Q h l Δ,
        ‖axisOneCompactOriginalError s Q h row ρ Δ i‖^2 := by
  apply le_of_mul_le_mul_left _ zero_lt_two
  rw [mul_sum]
  refine (sum_le_sum (s:=compactTriples s Q h l Δ)
    (fun _ hb => compact_offdiag_pair row ρ hrow hr hm hk hb)).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,compactReverse_sum,axisOneSumAllLabels]
  unfold axisOneRowCost
  ring

set_option maxHeartbeats 4000000 in
theorem axisOne_covariance
    (row : AxisOneRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hr : 0 < r) (hm : r+2*m = a+phase) (hk : r+a = 2*k+phase)
    (s Q h : K[X]) (l : ℕ) :
    (∑ M ∈ compactShortSide (s^2*Q) h l, ∑ π ∈ compactGoodAxes (s^2*Q) h M r,
      ∑ τ ∈ (compactGoodAxes (s^2*Q) h M r).erase π, compactOffDiag ρ s Q h a M π τ) ≤
      (qK K:ℝ)^(2*m) * ∑ Δ, ∑ i ∈ axisOneCompactAllLabels s Q h l Δ,
        ‖axisOneCompactOriginalError s Q h row ρ Δ i‖^2 := by
  rw [← compact_axis_exchange s Q h l hr (compactOffDiag ρ s Q h a),mul_sum]
  exact sum_le_sum fun Δ _ => axisOne_exchange_cost row ρ hrow hr hm hk s Q h l Δ

end
end SuperPolyChar2.Gap


/- Source Part64AxisOneMask -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Part63 Finset GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical
noncomputable section
noncomputable local instance AxisOneMaskfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

set_option maxHeartbeats 4000000 in
private theorem axis_mask_sum_bound {I : Type*} (A B : Finset I) (Y Z : I → ℂ)
    (hBA : B ⊆ A) (he : ∀ i ∈ A, i ∉ B → Y i = Z i)
    {R : ℝ} (hR : 0 ≤ R) (hY : ∀ i ∈ A, ‖Y i‖ ≤ R) (hZ : ∀ i ∈ A, ‖Z i‖ ≤ R) :
    ‖∑ i ∈ A, Y i‖^2 ≤ ‖∑ i ∈ A, Z i‖^2 + 4 * A.card * B.card * R^2 := by
  have h1 : ‖∑ i ∈ A, Y i‖ ≤ A.card * R := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hY
  have h2 : ‖∑ i ∈ A, Z i‖ ≤ A.card * R := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hZ
  have hdiff : ‖∑ i ∈ A, Y i‖ - ‖∑ i ∈ A, Z i‖ ≤ B.card * (2 * R) := by
    refine (norm_sub_norm_le _ _).trans ?_
    rw [← sum_sub_distrib, ← sum_subset hBA (by
      intro i hi hni
      exact sub_eq_zero.mpr (he i hi hni))]
    refine (norm_sum_le _ _).trans ?_
    have hu (i : I) (hi : i ∈ B) : ‖Y i - Z i‖ ≤ 2*R := by
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hY i (hBA hi)) (hZ i (hBA hi)))
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hu
  have h := mul_le_mul hdiff (add_le_add h1 h2)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  linarith only [h]

set_option maxHeartbeats 4000000 in
private theorem axis_mask_offdiag {I : Type*} [DecidableEq I] (A : Finset I) (Y : I → ℂ)
    {R : ℝ} (hY : ∀ i ∈ A, ‖Y i‖ ≤ R) :
    ‖∑ i ∈ A, Y i‖^2 ≤
      (∑ i ∈ A, ∑ j ∈ A.erase i, (Y i * star (Y j)).re) + A.card * R^2 := by
  have hnorm (z : ℂ) : ‖z‖^2 = (z * star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [hnorm, star_sum, sum_mul_sum, Complex.re_sum]
  simp_rw [Complex.re_sum]
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_erase_add A _ hi, ← hnorm]
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (hY i hi) 2)

variable {K : Type*} [Field K] [Fintype K] {D h M F e : K[X]} {r a : ℕ}

set_option maxHeartbeats 4000000 in
private theorem compact_axis_mask_point
    (hD : D ≠ 0) (hM : M ≠ 0) (hh : h ≠ 0) (hF : F ≠ 0) (hr : 0 < r)
    (Z : K[X] → ℂ) {p : ℂ} (hp : ‖p‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hZ : ∀ π ∈ monicIrredFinsetK K r, ‖Z π‖ ≤ L) :
    let G := (monicIrredFinsetK K r).filter fun π => ¬ π ∣ D*h*M
    let B := (D.natDegree+h.natDegree+M.natDegree+F.natDegree) / r
    ‖∑ π ∈ monicIrredFinsetK K r, ((if π ∣ D*F*h then 0 else Z π) - p)‖^2 ≤
      (∑ π ∈ G, ∑ τ ∈ G.erase π, ((Z π - p) * star (Z τ - p)).re) +
      (Iq K r : ℝ) * (1 + 4*(B:ℝ)) * (L+1)^2 := by
  intro G B
  let A := monicIrredFinsetK K r
  let bad := A.filter fun π => π ∣ D*h*M*F
  let Y := fun π => (if π ∣ D*F*h then 0 else Z π) - p
  let W := fun π => if ¬ π ∣ D*h*M then Z π - p else 0
  have hbw : bad.card ≤ B := by
    have hx := Part33a.card_irred_dvd_le (mul_ne_zero (mul_ne_zero (mul_ne_zero hD hh) hM) hF) hr
    rw [natDegree_mul (mul_ne_zero (mul_ne_zero hD hh) hM) hF,
      natDegree_mul (mul_ne_zero hD hh) hM, natDegree_mul hD hh] at hx
    exact hx
  have heq (π : K[X]) (hπ : π ∈ A) (hne : π ∉ bad) : Y π = W π := by
    have hx : ¬ π ∣ D*h*M*F := fun hd => hne (mem_filter.mpr ⟨hπ,hd⟩)
    have h1 : ¬ π ∣ D*F*h := fun hd =>
      hx ((hd.trans (dvd_mul_right (D*F*h) M)).trans (dvd_of_eq (by ring)))
    have h2 : ¬ π ∣ D*h*M := fun hd => hx (hd.trans (dvd_mul_right _ _))
    unfold Y W
    rw [ite_eq_right h1, ite_eq_left h2]
  have hy (π) (hπ : π ∈ A) : ‖Y π‖ ≤ L+1 := by
    apply (norm_sub_le _ _).trans
    exact add_le_add (by split; exact (norm_zero.trans_le hL); exact hZ π hπ) hp
  have hz (π) (hπ : π ∈ A) : ‖Z π-p‖ ≤ L+1 :=
    (norm_sub_le _ _).trans (add_le_add (hZ π hπ) hp)
  have hw (π) (hπ : π ∈ A) : ‖W π‖ ≤ L+1 := by
    unfold W
    split
    · exact hz π hπ
    · rw [norm_zero]; positivity
  have hdrop := axis_mask_sum_bound A bad Y W (filter_subset _ _) heq (by positivity) hy hw
  have hsum : (∑ π ∈ A, W π) = ∑ π ∈ G, (Z π-p) := by
    unfold G W A
    rw [sum_filter]
  rw [hsum] at hdrop
  have hdiag := axis_mask_offdiag G (fun π => Z π-p) (fun π hπ => hz π (mem_filter.mp hπ).1)
  have hcount : (G.card:ℝ) ≤ Iq K r := by exact_mod_cast (card_filter_le _ _)
  have hbad : (bad.card:ℝ) ≤ B := by exact_mod_cast hbw
  have ha : (A.card:ℝ) = Iq K r := rfl
  rw [ha] at hdrop
  have h1 := mul_le_mul_of_nonneg_right hcount (sq_nonneg (L+1))
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbad
    (by positivity : 0 ≤ 4*(Iq K r:ℝ))) (sq_nonneg (L+1))
  change ‖∑ π ∈ A, Y π‖^2 ≤ _
  linarith only [hdrop,hdiag,h1,h2]

set_option maxHeartbeats 4000000 in
theorem axisOne_mask_second
    (hD : D.Monic) (hM : M.Monic) (hh : h ≠ 0)
    (he : IsMonicOfDegree e (D.natDegree+a+gapN)) (hr : 0 < r)
    (Z : K[X] → MonicDegK K a → ℂ) {p : ℂ} (hp : ‖p‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hZ : ∀ π ∈ monicIrredFinsetK K r, ∀ X, ‖Z π X‖ ≤ L) :
    let G := (monicIrredFinsetK K r).filter fun π => ¬ π ∣ D*h*M
    let B := (2*D.natDegree+h.natDegree+M.natDegree+a+gapN) / r
    (∑ X : MonicDegK K a, ‖∑ π ∈ monicIrredFinsetK K r,
        ((if π ∣ D*(D*X.val+e)*h then 0 else Z π X) - p)‖^2) ≤
      (∑ π ∈ G, ∑ τ ∈ G.erase π, ∑ X : MonicDegK K a,
        ((Z π X - p) * star (Z τ X - p)).re) +
      (qK K:ℝ)^a * (Iq K r : ℝ) * (1 + 4*(B:ℝ)) * (L+1)^2 := by
  intro G B
  have hpt (X : MonicDegK K a) :
      ‖∑ π ∈ monicIrredFinsetK K r, ((if π ∣ D*(D*X.val+e)*h then 0 else Z π X) - p)‖^2 ≤
        (∑ π ∈ G, ∑ τ ∈ G.erase π, ((Z π X-p) * star (Z τ X-p)).re) +
        (Iq K r:ℝ) * (1 + 4*(B:ℝ)) * (L+1)^2 := by
    have hX : (D*X.val).Monic := hD.mul X.property.1
    have hd : (D*X.val).natDegree = D.natDegree+a := by
      rw [hD.natDegree_mul X.property.1, X.property.2]
    have hF := axisOne_shift_degree (show IsMonicOfDegree (D*X.val) (D.natDegree+a) from
      ⟨hd,hX⟩) he
    have hf : D.natDegree+h.natDegree+M.natDegree+(D*X.val+e).natDegree =
        2*D.natDegree+h.natDegree+M.natDegree+a+gapN := by
      rw [hF.natDegree_eq]
      omega
    have hpt' := compact_axis_mask_point hD.ne_zero hM.ne_zero hh hF.ne_zero hr
      (fun π => Z π X) hp hL (fun π hπ => hZ π hπ X)
    dsimp only at hpt'
    rw [hf] at hpt'
    exact hpt'
  refine (sum_le_sum (s := univ) (fun X _ => hpt X)).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_univ, card_monicDegK, nsmul_eq_mul, Nat.cast_pow,
    sum_comm]
  congr 1
  · exact sum_congr rfl fun _ _ => sum_comm
  · ring

end
end SuperPolyChar2.Gap

namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a Part63
open scoped Classical
noncomputable section
noncomputable local instance AxisOneWeightfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance AxisOneWeightfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {s Q h : K[X]} {J r k m l a d B : ℕ}
set_option maxHeartbeats 4000000 in
private theorem compact_Iq_pos (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (hr : 0 < r) : 0 < (Iq K r : ℝ) := by
  have hi := Iq_lower_bound (K := K) hr
  have hq : 0 < qK K ^ r := pow_pos Fintype.card_pos _
  exact_mod_cast Nat.pos_of_ne_zero (fun he : Iq K r = 0 => by
    rw [he, Nat.mul_zero, Nat.mul_zero] at hi; omega)

set_option maxHeartbeats 4000000 in
theorem axisOne_raw_lower {x π : K[X]} (hp : IsMonicOfDegree π r)
    (hx : IsMonicOfDegree x a) (hk : r+a=2*k+phase) :
    (axisD π x).degree < ((k+rise:ℕ):WithBot ℕ) := by
  have := gap_spec
  rcases phase_cases with h|h
  · have hu := Part64.axisOne_projection_mem (k:=k) hp hx (by omega)
    exact (mem_degreeLT.mp hu).trans_le (by exact_mod_cast Nat.le_add_right k rise)
  · have hd : (π*x).natDegree = 2*k+1 := by
      rw [hp.monic.natDegree_mul hx.monic,hp.natDegree_eq,hx.natDegree_eq]; omega
    have hu := axisD_monic_and_deg_of_odd_prod hp.monic hx.monic hd
    rw [degree_eq_natDegree hu.1.ne_zero,hu.2.1,Nat.cast_lt]
    omega

set_option maxHeartbeats 4000000 in
private theorem compact_raw_cap (s Q h M : K[X]) (ρ : Fin J → ℕ)
    (hs : s.Monic) (hQ : Q.Monic)
    (he : IsMonicOfDegree (compactAxisLift (s^2*Q) h M).2
      (2*s.natDegree+Q.natDegree+a+gapN))
    (hk : r+a = 2*k+phase) (hρ : ∀ i, 0 < ρ i)
    (hB : ∀ i, (s.natDegree + Q.natDegree+k+rise)/ρ i ≤ B)
    (π : K[X]) (hπ : π ∈ monicIrredFinsetK K r) (X : MonicDegK K a) :
    ‖compactAxisValue ρ s Q h M π (axisD π X.val)‖ ≤ (B:ℝ)^J := by
  obtain ⟨hp,hd,_⟩ := mem_monicIrredFinsetK.mp hπ
  have hπ' : IsMonicOfDegree π r := ⟨hd,hp⟩
  have hX : IsMonicOfDegree X.val a := ⟨X.property.2,X.property.1⟩
  have hu := real_long_degree hs hQ hπ' he hk (axisOne_raw_lower hπ' hX hk)
  exact compact_axis_divisor_mass hu hρ hB (s^2*Q)

set_option maxHeartbeats 4000000 in
theorem axisOne_w_raw
    (row : AxisOneRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hne : h ≠ 0)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+gapN))
    (hr : 0 < r) (hm : r+2*m = a+phase) (hk : r+a = 2*k+phase)
    (hρ : ∀ i, 0 < ρ i)
    (hB : ∀ i, (s.natDegree + Q.natDegree+k+rise)/ρ i ≤ B)
    (hp : 0 < compactWitnessDensity ρ (s^2*Q)) :
    let T := (2*(s^2*Q).natDegree+h.natDegree+l+a+gapN)/r
    compactWError ρ s Q h l a r * ((Iq K r:ℝ)^2*(compactWitnessDensity ρ (s^2*Q))^2) ≤
      (qK K:ℝ)^(2*m) * (∑ Δ, ∑ i ∈ axisOneCompactAllLabels s Q h l Δ,
        ‖axisOneCompactOriginalError s Q h row ρ Δ i‖^2) +
      (qK K:ℝ)^l * ((qK K:ℝ)^a * (Iq K r:ℝ) * (1+4*(T:ℝ)) * ((B:ℝ)^J+1)^2) := by
  intro T
  let D := s^2*Q
  let Z := compactAxisValue ρ s Q h
  let I := (Iq K r:ℝ)
  let p := compactWitnessDensity ρ D
  let G (M : K[X]) := compactGoodAxes D h M r
  let U := (qK K:ℝ)^a * I * (1+4*(T:ℝ)) * ((B:ℝ)^J+1)^2
  have hp' : ‖(p:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs,abs_of_pos hp]
    exact compact_axis_density_le_one ρ D
  have hrow' (M) (hM : M ∈ compactShortSide D h l) :
      (∑ X : MonicDegK K a,
        ‖compactAxisWeight ρ r s Q h (compactAxisLift D h M).2 X.val - 1‖^2) *
        (I^2*p^2) ≤
      (∑ π ∈ G M, ∑ τ ∈ (G M).erase π, compactOffDiag ρ s Q h a M π τ) + U := by
    obtain ⟨hM,hc,_⟩ := compactShortSide_mem.mp hM
    have hDd : IsMonicOfDegree D (2*s.natDegree+Q.natDegree) := by
      refine ⟨?_,(hs.pow 2).mul hQ⟩
      unfold D
      rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow]
    have he := (axisOne_lift_stats hDd hM hc hh).2.2
    have he' : IsMonicOfDegree ((compactAxisLift D h M).2) (D.natDegree+a+gapN) := by
      rw [hDd.natDegree_eq]
      exact he
    have hbnd := axisOne_mask_second hDd.monic hM.monic hne he' hr
      (fun π X => Z M π (axisD π X.val)) hp' (by positivity : 0 ≤ (B:ℝ)^J)
      (compact_raw_cap s Q h M ρ hs hQ he hk hρ hB)
    dsimp only at hbnd
    rw [hM.natDegree_eq] at hbnd
    rw [sum_mul]
    refine le_trans (le_of_eq (sum_congr rfl fun X _ => ?_)) hbnd
    exact compact_axis_weight_center ρ s Q h M X.val hr hp
  unfold compactWError
  rw [sum_mul]
  refine (sum_le_sum hrow').trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add (axisOne_covariance row ρ hrow hr hm hk s Q h l)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast compactShortSide_card D h l)
      (by unfold U I; positivity))

set_option maxHeartbeats 4000000 in
private theorem compact_w_divide {F I X Y p R L C E V : ℝ}
    (hf : 0 < F) (hi : 0 < I) (hR : 0 < R) (hl : 0 < L) (hp : 0 < p)
    (hX : X = F * R)
    (hx : V * (I^2*p^2) ≤ F*Y + L * (X*I*C*E)) :
    V / (X*L) ≤ Y/(I^2*R*L*p^2) + C*E/(I*p^2) := by
  subst X
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < I^2*p^2 by positivity)
  refine hx.trans_eq ?_
  field_simp

set_option maxHeartbeats 4000000 in
theorem axisOne_w_finite
    (row : AxisOneRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hne : h ≠ 0)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+gapN))
    (hr : 0 < r) (hm : r+2*m = a+phase) (hk : r+a = 2*k+phase)
    (hρ : ∀ i, 0 < ρ i)
    (hB : ∀ i, (s.natDegree + Q.natDegree+k+rise)/ρ i ≤ B)
    (hp : 0 < compactWitnessDensity ρ (s^2*Q)) :
    let T := (2*(s^2*Q).natDegree+h.natDegree+l+a+gapN)/r
    let p := compactWitnessDensity ρ (s^2*Q)
    compactWError ρ s Q h l a r / ((qK K:ℝ)^a * (qK K:ℝ)^l) ≤
      (∑ Δ, ∑ i ∈ axisOneCompactAllLabels s Q h l Δ, ‖axisOneCompactOriginalError s Q h row ρ Δ i‖^2) /
        ((Iq K r:ℝ)^2 * (qK K:ℝ)^(r-phase) * (qK K:ℝ)^l * p^2) +
      (1+4*(T:ℝ)) * ((B:ℝ)^J+1)^2 / ((Iq K r:ℝ)*p^2) := by
  intro T p
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  exact compact_w_divide (pow_pos hq _) (compact_Iq_pos K hr)
    (pow_pos hq _) (pow_pos hq _) hp
    (show (qK K:ℝ)^a = (qK K:ℝ)^(2*m) * (qK K:ℝ)^(r-phase) by
      rw [← pow_add,show 2*m+(r-phase)=a by have := gap_spec; omega])
    (axisOne_w_raw row ρ hrow hs hQ hne hh hr hm hk hρ hB hp)

set_option maxHeartbeats 4000000 in
private theorem compact_diag_decay {n A T : ℕ} {p : ℝ}
    (hr : 0 < r) (hrn : r ≤ n) (hn : 4 ≤ n) (hT : T ≤ 3*n)
    (hp : 1 ≤ p*(n:ℝ)^(2*J))
    (hpow : (n:ℝ)^(6*J+3+A) ≤ (qK K:ℝ)^r) :
    (1+4*(T:ℝ))*((n:ℝ)^J+1)^2 / ((Iq K r:ℝ)*p^2) ≤ 52/(n:ℝ)^A := by
  have hi := compact_Iq_pos K hr
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := zero_lt_one.trans_le hn'
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have hp' : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hT' : (T:ℝ) ≤ 3*n := by exact_mod_cast hT
  have h₁ : 1+4*(T:ℝ) ≤ 13*(n:ℝ) := by linarith only [hn',hT']
  have h₂ : (n:ℝ)^J+1 ≤ 2*(n:ℝ)^J := by linarith [one_le_pow₀ (n:=J) hn']
  have h₃ : 1/p ≤ (n:ℝ)^(2*J) := (div_le_iff₀ hp').mpr (by rwa [mul_comm _ p])
  have h₄ : (qK K:ℝ)^r / (Iq K r:ℝ) ≤ (n:ℝ)^2 := by
    rw [div_le_iff₀ hi]
    have hi₀ := Iq_lower_bound (K:=K) hr
    have hle : 2*r ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) hrn
    rw [← Nat.mul_assoc] at hi₀
    exact_mod_cast hi₀.trans (Nat.mul_le_mul_right _ hle)
  rw [div_le_div_iff₀ (mul_pos hi (pow_pos hp' _)) (pow_pos hn0 _)]
  apply le_of_mul_le_mul_right _ (show 0 < (1/p)^2*((qK K:ℝ)^r / Iq K r) by positivity)
  calc
    _ ≤ 13*(n:ℝ)*(2*(n:ℝ)^J)^2 * (n:ℝ)^A *
        (((n:ℝ)^(2*J))^2*(n:ℝ)^2) := by gcongr
    _ = 52*(n:ℝ)^(6*J+3+A) := by
      rw [show 6*J+3+A = J*2+1+A+(2*J)*2+2 by omega, pow_add,pow_add,pow_add,
        pow_add,pow_mul,pow_mul]
      ring
    _ ≤ 52*(qK K:ℝ)^r := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = _ := by field_simp

set_option maxHeartbeats 4000000 in
theorem axisOne_weight_uniform (H : HayesSqrtRoots K) (hJ : 0 < J) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ A : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ d l v : ℕ, l ≤ d → 68*n ≤ J*(n-2*d) → J*v ≤ n → rise ≤ v →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k+phase = r+m ∧ d+l+(n+1-d-l) = n+1 ∧
      r+2*m = n+1-d-l+phase ∧ r+(n+1-d-l) = 2*k+phase ∧
    let ρ := witnessDegree J (d+r+v)
    StrictMono ρ ∧ (∑ i, ρ i) = d+r+v ∧
      (∀ i, 0 < ρ i ∧ d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r) ∧
    ∀ (s Q h : K[X]), s.Monic → Q.Monic → Squarefree Q → IsCoprime Q h → h ≠ 0 →
      IsMonicOfDegree h (n+1+gapN) → Q.natDegree+2*s.natDegree = d →
      s.natDegree ≤ (Nat.clog 2 n)^2 →
    1 ≤ compactWitnessDensity ρ (s^2*Q) * (n:ℝ)^(2*J) ∧
    compactWError ρ s Q h l (n+1-d-l) r / ((qK K:ℝ)^(n+1-d-l)*(qK K:ℝ)^l) ≤
      C₁ / (n:ℝ)^A := by
  obtain ⟨C₁,hC,h⟩ := axisOneGoodUniform H hJ
  refine ⟨C₁+52,by positivity,?_⟩
  intro A
  obtain ⟨N,hN⟩ := h A
  refine ⟨max N (max (2^(10+J)) ((J*(16+J*J+J) + J*(16*(6*J+5+A)) + 6)^2)),?_⟩
  intro n hn d l v hl hd hv hgv z
  have gs := gap_spec
  obtain ⟨hn₀,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn'
  obtain ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hpos⟩ := hN n hn₀ d l v hl hd hv hgv
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  obtain ⟨hroom,hbig,hJn,hu,hlog,_,hv'⟩ := compact_axis_schedule (A:=A) hq hJ hn₂ hd hv
  have htn : d+r+v ≤ n := by omega
  have hmJ := Nat.mul_le_mul_left J hm
  have hrJ := Nat.mul_le_mul_left J hr
  obtain ⟨hmono,_,hsum,hdeg⟩ := longAxis_witnessDegrees_of_budget
    (J:=J) (t:=d+r+v) (m:=m) (r:=r) hJ (by omega) (by omega) (by omega)
  refine ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,?_⟩
  intro ρ
  refine ⟨hmono,hsum,fun i => ⟨(hdeg i).1,(hdeg i).2.1,(hdeg i).2.2.2.1,(hdeg i).2.2.2.2.1⟩,?_⟩
  intro s Q h hs hQ hsq hc hne hh hD hsmall
  have hcut := compact_axis_square_cut (J:=J) hJ hn₁ hsmall (le_refl z)
  obtain ⟨row,hrow,hmain⟩ := hpos s Q h hs hQ hsq hc hh hD hcut
  have hdD : (s^2*Q).natDegree = d := by rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow]; omega
  have hhh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+(n+1-d-l)+gapN) := by
    rwa [show 2*s.natDegree+Q.natDegree+l+(n+1-d-l)+gapN=n+1+gapN by omega]
  have hB (i) : (s.natDegree + Q.natDegree+k+rise)/ρ i ≤ n := (Nat.div_le_self _ _).trans (by omega)
  have hρ (i) : 0 < ρ i ∧ ρ i ≤ n ∧ 4*(s^2*Q).natDegree ≤ qK K ^ ρ i := by
    obtain ⟨hp,ht,_,hm',_⟩ := hdeg i
    have hsg := Nat.mul_le_mul_left n.sqrt (show J*2 ≤ 6*J+5+A by omega)
    rw [Nat.mul_comm J 2, Nat.mul_left_comm, Nat.mul_comm n.sqrt J] at hsg
    have hbig' : 2*n.sqrt ≤ ρ i := by
      apply Nat.le_of_mul_le_mul_left _ hJ
      rw [Nat.mul_left_comm]
      unfold ρ
      omega
    refine ⟨hp,by unfold ρ; omega,?_⟩
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) hbig')
    rw [Nat.mul_comm 2, pow_mul]
    exact (Nat.mul_le_mul (by omega : 4 ≤ n) (by omega : (s^2*Q).natDegree ≤ n)).trans
      ((sq n).symm.le.trans (Nat.pow_le_pow_left hu _))
  have hp := compact_axis_density_lower ((hs.pow 2).mul hQ).ne_zero (n:=n) (by omega) ρ hρ
  have hp' := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hadj := axisOne_w_finite row ρ (fun Δ hΔ => (hrow Δ hΔ).1) hs hQ hne hhh
    (by omega) hrm hk (fun i => (hρ i).1) hB hp'
  have hcost : (n:ℝ)^(6*J+3+A) ≤ (qK K:ℝ)^r := by
    have hb := Nat.mul_le_mul_left n.sqrt (show 6*J+3+A ≤ 6*J+5+A by omega)
    exact_mod_cast ((Nat.pow_le_pow_left hu (6*J+3+A)).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (show n.sqrt*(6*J+3+A) ≤ r by omega)))
  have hdg : h.natDegree = n+1+gapN := hh.natDegree_eq
  have hr₂ : 2≤r := by omega
  have ht : (2*(s^2*Q).natDegree+h.natDegree+l+(n+1-d-l)+gapN)/r ≤ 3*n := by
    apply Nat.div_le_of_le_mul
    have hR := Nat.mul_le_mul_left (3*n) hr₂
    have hR' := Nat.mul_le_mul_right (3*n) hr₂
    omega
  exact ⟨hp,hadj.trans ((add_le_add hmain (compact_diag_decay (by omega) (by omega)
    (by omega) ht hp hcost)).trans_eq (add_div _ _ _).symm)⟩

end
end SuperPolyChar2.Gap
