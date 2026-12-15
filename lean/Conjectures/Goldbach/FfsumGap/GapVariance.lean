import Conjectures.Goldbach.FfsumGap.GapRows

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/

namespace SuperPolyChar2.Gap

variable [Lag]

set_option maxHeartbeats 4000000 in
abbrev phase : ℕ := (gapN-1) % 2

set_option maxHeartbeats 4000000 in
abbrev rise : ℕ := gapN/2

set_option maxHeartbeats 4000000 in
abbrev extra : ℕ := (gapN-1)/2

set_option maxHeartbeats 4000000 in
lemma phase_cases : phase=0 ∨ phase=1 := by unfold phase; omega

set_option maxHeartbeats 4000000 in
lemma gap_spec : gapN=2*extra+phase+1 ∧ rise=extra+phase ∧ phase≤1 := by
  have gp := gap_pos
  unfold phase extra rise
  omega

open Polynomial GoldbachF2tExp2CorrAux.Part27a1 Part32a Part63
open scoped Classical

set_option maxHeartbeats 4000000 in
noncomputable def reb (K : Type*) [Field K] (a : ℕ) : K[X] :=
  if phase=0 then X^(a+1) else 0

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
abbrev AxisOneRows (K : Type*) [Field K] [Fintype K] [CharP K 2] (r k m : ℕ) :=
  ∀ Δ : degreeLT K r, RayAxis Δ.val r →
    (degreeLT K (r-phase) × degreeLT K m ≃ MonicDegK K k)

set_option maxHeartbeats 4000000 in
theorem axisOne_rows_exist {a r m k : ℕ} (hr : 0<r)
    (hm : r+2*m=a+phase) (hk : r+a=2*k+phase) :
    ∃ row : AxisOneRows K r k m, ∀ Δ, Δ.val ≠ 0 →
      (∀ b i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val) ∧
      ∃ E : RayAxis Δ.val r →
        (degreeLT K (r-phase) × degreeLT K m × degreeLT K m ≃ MonicDegK K a),
        ∀ b i x y,
          axisD b.val.1 ((E b (i,x,y)).val+reb K a) = (row Δ b (i,x)).val := by
  unfold AxisOneRows reb
  rcases phase_cases with h | h
  · rw [h]
    simp only [Nat.sub_zero,ite_true]
    exact Part64.axisOne_rows_exist (K:=K) (r:=r) (m:=m) (k:=k) (a:=a) (by omega) (by omega)
  · rw [h]
    simp only [one_ne_zero,ite_false,add_zero]
    exact compact_axis_rows_exist (K:=K) (u:=a) (m:=m) (k:=k) hr (by omega) (by omega)

end
end SuperPolyChar2.Gap
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial GoldbachF2tExp2CorrAux.Part27a1 Part32a Part63
open scoped Classical
noncomputable section
noncomputable local instance AxisOneGeometryfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance AxisOneGeometryfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
omit [Fintype K] [CharP K 2] in
theorem axisOne_lift_stats {D M h : K[X]} {d a e : ℕ}
    (hD : IsMonicOfDegree D d) (hM : IsMonicOfDegree M e) (hc : IsCoprime D M)
    (hh : IsMonicOfDegree h (d+e+a+gapN)) :
    (compactAxisLift D h M).1.degree < M.degree ∧
    M*(compactAxisLift D h M).2 = D*(compactAxisLift D h M).1+h ∧
    IsMonicOfDegree (compactAxisLift D h M).2 (d+a+gapN) := by
  obtain ⟨ha,hb,_⟩ := compact_axis_lift_stats (h:=h) hD.monic hM hc
    (u:=a+gapN+1) (by rw [degree_eq_natDegree hh.ne_zero,hh.natDegree_eq,hD.natDegree_eq,
      Nat.cast_lt];
                      omega)
  refine ⟨ha,hb,?_⟩
  let A := (compactAxisLift D h M).1
  let B := (compactAxisLift D h M).2
  have hsmall : (D*A).degree < h.degree := by
    by_cases hiz : A = 0
    · simpa only [hiz,mul_zero,degree_zero] using bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hh.ne_zero)
    have ha' : A.natDegree < e := by
      change A.degree < M.degree at ha
      rwa [degree_eq_natDegree hiz, degree_eq_natDegree hM.ne_zero, hM.natDegree_eq, Nat.cast_lt] at ha
    rw [degree_eq_natDegree (mul_ne_zero hD.ne_zero hiz), natDegree_mul hD.ne_zero hiz,
      hD.natDegree_eq, degree_eq_natDegree hh.ne_zero, hh.natDegree_eq, Nat.cast_lt]
    omega
  have hp : (D*A+h).Monic := by rw [add_comm]; exact hh.monic.add_of_left hsmall
  have hpb : (M*B).Monic := hb ▸ hp
  have hBm : B.Monic := by
    change (M*B).Monic at hpb
    rw [Monic,leadingCoeff_mul,hM.monic.leadingCoeff,one_mul] at hpb
    exact hpb
  have hd : (M*B).natDegree = d+e+a+gapN := by
    rw [hb, add_comm, natDegree_add_eq_left_of_degree_lt hsmall,hh.natDegree_eq]
  have hm := hM.monic.natDegree_mul hBm
  rw [hd,hM.natDegree_eq] at hm
  change IsMonicOfDegree B _
  exact ⟨by omega,hBm⟩

end
end SuperPolyChar2.Gap

namespace SuperPolyChar2.Gap
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a Part63
open scoped Classical
noncomputable section
variable [Lag] {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {s Q h π : K[X]} {r k l a : ℕ}

export SuperPolyChar2.Part64 (axisOne_conductor_rebase)

set_option maxHeartbeats 4000000 in
lemma phys_lower (hp : IsMonicOfDegree π r) (hk : r+a=2*k+phase) (U : MonicDegK K k) :
    (U.val+axisD π (reb K a)).degree < ((k+rise:ℕ):WithBot ℕ) := by
  have spec := gap_spec
  rcases phase_cases with hx | hx
  · rw [reb,if_pos hx]
    have hd : (π*X^(a+1)).natDegree = 2*k+1 := by
      rw [hp.monic.natDegree_mul (monic_X_pow _),hp.natDegree_eq,natDegree_X_pow]
      omega
    have hφ := axisD_monic_and_deg_of_odd_prod hp.monic (monic_X_pow _) hd
    rw [←CharTwo.sub_eq_add]
    exact (jet_eq_iff (g:=0) U.property.1 U.property.2 hφ.1 hφ.2.1
      (Nat.zero_le k) |>.mp ((wildTopEquiv K 0).injective (Subsingleton.elim _ _))).trans_le
        (by exact_mod_cast (show k-0 ≤ k+rise by omega))
  · rw [reb,if_neg (by omega)]
    have h0 : axisD π 0 = 0 := by simp [axisD]
    rw [h0,add_zero,degree_eq_natDegree U.property.1.ne_zero,U.property.2,Nat.cast_lt]
    omega

set_option maxHeartbeats 4000000 in
lemma real_long_degree {b : K[X]} (hs : s.Monic) (hQ : Q.Monic) (hπ : IsMonicOfDegree π r)
    (hb : IsMonicOfDegree b (2*s.natDegree+Q.natDegree+a+gapN))
    (hk : r+a=2*k+phase) {U : K[X]} (hU : U.degree < ((k+rise:ℕ):WithBot ℕ)) :
    IsMonicOfDegree (longConductor π s Q b U) (s.natDegree+Q.natDegree+k+rise) := by
  let L := s.natDegree+Q.natDegree+k+rise
  have hπQ := hπ.monic.mul hQ
  have hd : (π*Q*b).natDegree = 2*L+1 := by
    rw [hπQ.natDegree_mul hb.monic,hπ.monic.natDegree_mul hQ,hπ.natDegree_eq,hb.natDegree_eq]
    have := gap_spec
    unfold L
    omega
  have hv := axisD_monic_and_deg_of_odd_prod hπQ hb.monic hd
  have hu : (s*Q*U).degree < (axisD (π*Q) b).degree := by
    by_cases hz : U = 0
    · simpa [hz] using bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hv.1.ne_zero)
    rw [degree_eq_natDegree hz,Nat.cast_lt] at hU
    rw [degree_eq_natDegree (mul_ne_zero (hs.mul hQ).ne_zero hz),
      natDegree_mul (hs.mul hQ).ne_zero hz, hs.natDegree_mul hQ, degree_eq_natDegree hv.1.ne_zero,
      hv.2.1,Nat.cast_lt]
    unfold L
    omega
  unfold longConductor
  rw [add_comm]
  exact ⟨(natDegree_add_eq_left_of_degree_lt hu).trans hv.2.1,hv.1.add_of_left hu⟩

set_option maxHeartbeats 4000000 in
theorem axisOne_full_conductor {b : K[X]} (hs : s.Monic) (hQ : Q.Monic)
    (hπ : IsMonicOfDegree π r) (U : MonicDegK K k) (hk : r+a=2*k+phase)
    (hb : IsMonicOfDegree (b+s^2*Q*reb K a) (2*s.natDegree+Q.natDegree+a+gapN)) :
    IsMonicOfDegree (longConductor π s Q b U.val) (s.natDegree+Q.natDegree+k+rise) := by
  rw [←axisOne_conductor_rebase π s Q b U.val (reb K a)]
  exact real_long_degree hs hQ hπ hb hk (phys_lower hπ hk U)

set_option maxHeartbeats 4000000 in
def axisOneRebasedOffset (s Q h M : K[X]) (a : ℕ) : K[X] :=
  (compactAxisLift (s^2*Q) h M).2+s^2*Q*reb K a

set_option maxHeartbeats 4000000 in
omit [Fintype K] in
theorem axisOne_rebased_lift {M : K[X]}
    (hs : s.Monic) (hQ : Q.Monic) (hM : IsMonicOfDegree M l)
    (hc : IsCoprime (s^2*Q) M)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+gapN)) :
    M*axisOneRebasedOffset s Q h M a =
      s^2*Q*((compactAxisLift (s^2*Q) h M).1+M*reb K a)+h ∧
    IsMonicOfDegree (axisOneRebasedOffset s Q h M a+s^2*Q*reb K a)
      (2*s.natDegree+Q.natDegree+a+gapN) := by
  have hD : IsMonicOfDegree (s^2*Q) (2*s.natDegree+Q.natDegree) := by
    refine ⟨?_,(hs.pow 2).mul hQ⟩
    rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow]
  obtain ⟨_,hE,hB⟩ := axisOne_lift_stats hD hM hc hh
  unfold axisOneRebasedOffset
  exact ⟨by linear_combination hE, by rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero]⟩

set_option maxHeartbeats 4000000 in
theorem axisOne_rebased_conductor (π s Q h M Z : K[X]) (a : ℕ) :
    longConductor π s Q (axisOneRebasedOffset s Q h M a)
      (axisD π (Z+reb K a)) =
    axisD (π*Q) (s^2*Q*Z+(compactAxisLift (s^2*Q) h M).2) := by
  rw [axisOneRebasedOffset,axisD_add,axisOne_conductor_rebase,longConductor_eq_axisD]

end
end SuperPolyChar2.Gap

namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part63
open scoped Classical
noncomputable local instance AxisOneRayVariancefintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance AxisOneRayVariancefintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
private theorem variance_q_pos (K : Type*) [Field K] [Fintype K] :
    0 < (qK K : ℝ) := by
  exact_mod_cast (show 0 < qK K from Fintype.card_pos)

set_option maxHeartbeats 4000000 in
theorem axisOne_bucket_scale {q C p N Y : ℝ} (d b l r m ν : ℕ)
    (hq : 0 < q) (hN : 0 < N) (hp : 0 < p)
    (hY : Y ≤ q^r *
        (C * q^(ν + d + r + extra) / q^(b+m) * ((b+r : ℕ) : ℝ))) :
    Y / (N^2 * q^(r-phase) * q^l * p^2) ≤
      ((q^r / N)^2 * ((b+r : ℕ) : ℝ) * C / p^2) * (q^(d+ν+extra) / q^(b+l+(r-phase)+m)) := by
  refine (div_le_div_of_nonneg_right hY (by positivity : 0 ≤ N^2 * q^(r-phase) * q^l * p^2)).trans_eq ?_
  simp only [pow_add]
  field_simp

set_option maxHeartbeats 4000000 in
theorem axisOne_bucket_exponent_aux {d b l r m n s D : ℕ}
    (hD : D + 2*b = d) (hm : 2*m + d + l + r + 1 = n + phase) (hS : 4*rise ≤ s)
    (hsmall : 2*b ≤ s) (hmLower : s ≤ m) (hgap : 3*d+s+1≤l+n+r) :
    d + (r+l-D) + extra + (s/2)/2 ≤ b+l+(r-phase)+m := by
  have := gap_spec
  omega

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
structure AxisOneRayBucket (s Q h Δ g : K[X]) (r k m l t : ℕ) (Γ : Type*)
    (S : Finset (RayLabel Δ r Γ)) (E : RayLabel Δ r Γ → ℂ) (C₀ : ℝ) where
  R : K[X]
  c : K
  δ : ℕ
  w : ℕ
  hR : R.Monic
  hg : g.Monic
  hδ : Δ.natDegree + δ = r + extra
  hmod : g * R = s * Q * Δ * C c
  hlen : t+w = R.natDegree + m + δ
  row : RayAxis Δ r → (Γ × degreeLT K m ≃ MonicDegK K k)
  hrow : ∀ b i z, (row b (i,z)).val = (row b (i,0)).val + Δ * z.val
  a : K[X] → K[X]
  e : K[X] → K[X]
  label : RayLabel Δ r Γ → ResidualRay R δ
  hm : ∀ i ∈ S, IsMonicOfDegree i.2.1 l
  hc : ∀ i ∈ S, IsCoprime i.1.val.1 i.2.1
  hπ : ∀ i ∈ S, IsCoprime Q i.1.val.1
  hlift : ∀ i ∈ S, i.2.1 * e i.2.1 = s^2 * Q * a i.2.1 + h
  hlabel : ∀ i ∈ S, ∃ P : MonicDegK K (t+w),
    longConductor i.1.val.1 s Q (e i.2.1) (row i.1 (i.2.2,0)).val = g * P.val ∧
    axisRayData R δ P = ((label i).1.val,(label i).2)
  I : Finset (RayChar (ResidualRay R δ))
  A : RayChar (ResidualRay R δ) → ℂ
  U : ℝ
  hn : ∀ χ ∈ I, χ ≠ 1
  hA : ∀ χ ∈ I, ‖A χ‖ ≤ U
  hU : U^2 ≤ C₀ * (qK K : ℝ)^t
  hE : ∀ i ∈ S, E i =
    (∑ χ ∈ I, (A χ * residualSum w χ) * star (charVal χ (label i))) /
      ((qK K : ℂ)^m * Nat.card (ResidualRay R δ))

namespace AxisOneRayBucket
variable {s Q h Δ g : K[X]} {r k m l t d b : ℕ} {Γ : Type*}
  {S : Finset (RayLabel Δ r Γ)} {E : RayLabel Δ r Γ → ℂ} {C₀ : ℝ}

set_option maxHeartbeats 4000000 in
theorem gcd_dvd (B : AxisOneRayBucket s Q h Δ g r k m l t Γ S E C₀)
    (hsq : Squarefree Q) (hh : IsCoprime Q h) (hne : S.Nonempty) :
    g ∣ s * Δ := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨P,hP,_⟩ := B.hlabel i hi
  have hcop := longConductor_coprime (B.row i.1 (i.2.2,0)).val
    (B.hlift i hi) hsq (B.hπ i hi) hh
  rw [hP] at hcop
  have hu : IsUnit (C B.c) := by
    have hne' : s * Q * Δ * C B.c ≠ 0 := by
      rw [← B.hmod]
      exact (B.hg.mul B.hR).ne_zero
    have hc : B.c ≠ 0 := fun e => hne' (by rw [e, map_zero, mul_zero])
    exact (isUnit_iff_ne_zero.mpr hc).map C
  have hd : g ∣ s * Q * Δ * C B.c := ⟨B.R, B.hmod.symm⟩
  rw [hu.dvd_mul_right, mul_right_comm] at hd
  exact hcop.of_mul_right_left.symm.dvd_of_dvd_mul_right hd

set_option maxHeartbeats 4000000 in
theorem degree_budget (B : AxisOneRayBucket s Q h Δ g r k m l t Γ S E C₀)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d) :
    t+B.w + g.natDegree + b = d + r + m + extra := by
  have hne : s * Q * Δ * C B.c ≠ 0 := by
    rw [← B.hmod]
    exact (B.hg.mul B.hR).ne_zero
  obtain ⟨h₀,hc⟩ := mul_ne_zero_iff.mp hne
  obtain ⟨h₁,hΔ⟩ := mul_ne_zero_iff.mp h₀
  obtain ⟨hs,hQ⟩ := mul_ne_zero_iff.mp h₁
  have he := congrArg Polynomial.natDegree B.hmod
  rw [natDegree_mul B.hg.ne_zero B.hR.ne_zero, natDegree_mul h₀ hc,
    natDegree_mul h₁ hΔ, natDegree_mul hs hQ, natDegree_C] at he
  have hδ := B.hδ
  have hl := B.hlen
  omega

set_option maxHeartbeats 4000000 in
theorem variance (B : AxisOneRayBucket s Q h Δ g r k m l t Γ S E C₀)
    (hs : s*Q ≠ 0) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d) :
    (∑ i ∈ S, ‖E i‖^2) ≤
      C₀ * (qK K : ℝ)^((r+l-Q.natDegree) + d + r + extra) / (qK K : ℝ)^(b+m)
        * (1 / (qK K : ℝ)^g.natDegree) := by
  let := residualRayFintype B.hR B.δ
  have hsize (y : ResidualRay B.R B.δ) :
      (S.filter (fun i => B.label i = y)).card ≤ Fintype.card K ^ (r+l-Q.natDegree) := by
    let T := S.filter (fun i => B.label i = y)
    have hmemb (i : ↥T) := (mem_filter.mp i.property)
    choose Y hY using fun i : ↥T => B.hlabel i.val (hmemb i).1
    refine rayLabel_bucket_card_le B.row B.hrow B.a B.e T Y (y.1.val, y.2)
      hs B.hR.ne_zero B.hlen B.hmod hsq hh (fun i => B.hm i.val (hmemb i).1)
      (fun i => B.hc i.val (hmemb i).1) (fun i => B.hlift i.val (hmemb i).1)
      (fun i => (hY i).1) ?_
    intro i
    rw [(hY i).2, (hmemb i).2]
  have h1 := residual_bucket_normalized B.hR B.w m S B.label B.I B.hn B.A _ B.U hsize B.hA
  have hq := variance_q_pos K
  refine (le_of_eq ?_).trans (h1.trans ?_)
  · apply sum_congr rfl
    intro i hi
    rw [B.hE i hi, Nat.card_eq_fintype_card]
  rw [Nat.cast_pow]
  change ((qK K : ℝ)^(r+l-Q.natDegree) * _ * _) / _ ≤ _
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left B.hU (pow_pos hq _).le) (pow_pos hq B.w).le)
    (sq_nonneg _)).trans_eq ?_
  rw [div_mul_div_comm, mul_one]
  have hdeg := B.degree_budget hb hD
  generalize (r+l-Q.natDegree) = ν
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have he : ν+t+B.w+(b+m)+g.natDegree=ν+d+r+m+m+extra := by omega
  calc
    _ = C₀ * (qK K : ℝ)^(ν+t+B.w+(b+m)+g.natDegree) := by simp only [pow_add]; ring
    _ = _ := by rw [he]; simp only [pow_add]; ring

end AxisOneRayBucket

section Joint
variable {s Q h : K[X]} {r k m l t d b : ℕ} {Γ : Type*} {C₀ p : ℝ}

set_option maxHeartbeats 4000000 in
theorem axisOne_joint_ray_bucket_variance
    (S : ∀ Δ : degreeLT K r, Finset (RayLabel Δ.val r Γ))
    (g : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → K[X])
    (E : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → ℂ)
    (data : ∀ Δ, ∀ a ∈ (S Δ).image (g Δ),
      AxisOneRayBucket s Q h Δ.val a r k m l t Γ
        ((S Δ).filter fun i => g Δ i = a) (E Δ) C₀)
    (hs : s*Q ≠ 0) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d)
    (hC : 0 ≤ C₀) (hI : 0 < Iq K r) (hp : 0 < p) :
    (∑ Δ, ∑ i ∈ S Δ, ‖E Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^(r-phase) * (qK K : ℝ)^l * p^2) ≤
      (((qK K : ℝ)^r / Iq K r)^2 * ((b+r : ℕ) : ℝ) * C₀ / p^2) *
        ((qK K : ℝ)^(d+(r+l-Q.natDegree)+extra) / (qK K : ℝ)^(b+l+(r-phase)+m)) := by
  have hq := variance_q_pos K
  have hI' : 0 < (Iq K r : ℝ) := by exact_mod_cast hI
  refine axisOne_bucket_scale (C := C₀) d b l r m (r+l-Q.natDegree) hq hI' hp ?_
  refine joint_bucket_sum_le (b := b) S g E _ (by positivity) ?_ ?_
  · intro Δ i hi
    let B := data Δ (g Δ i) (mem_image_of_mem _ hi)
    have hd := B.gcd_dvd hsq hh ⟨i, mem_filter.mpr ⟨hi,rfl⟩⟩
    have hne : s * Q * Δ.val * C B.c ≠ 0 := by
      rw [← B.hmod]
      exact (B.hg.mul B.hR).ne_zero
    have hz := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).1).2
    have hs' := (mul_ne_zero_iff.mp hs).1
    have hle := natDegree_le_of_dvd hd (mul_ne_zero hs' hz)
    rw [natDegree_mul hs' hz, hb] at hle
    exact ⟨B.hg, hle.trans_lt (Nat.add_lt_add_left
      (natDegree_lt_of_mem_degreeLTK Δ.property hz) _)⟩
  · exact fun Δ a ha => (data Δ a ha).variance hs hsq hh hb hD

set_option maxHeartbeats 4000000 in
theorem axisOne_joint_ray_bucket_variance_saving
    (S : ∀ Δ : degreeLT K r, Finset (RayLabel Δ.val r Γ))
    (g : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → K[X])
    (E : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → ℂ)
    (data : ∀ Δ, ∀ a ∈ (S Δ).image (g Δ),
      AxisOneRayBucket s Q h Δ.val a r k m l t Γ
        ((S Δ).filter fun i => g Δ i = a) (E Δ) C₀)
    (hs : s*Q ≠ 0) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d)
    (hC : 0 ≤ C₀) (hI : 0 < Iq K r) (hp : 0 < p)
    (n z : ℕ) (hm : 2*m + d + l + r + 1 = n+phase) (hS : 4*rise ≤ z)
    (hsmall : 2*b ≤ z) (hmLower : z ≤ m) (hgap : 3*d+z+1≤l+n+r) :
    (∑ Δ, ∑ i ∈ S Δ, ‖E Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^(r-phase) * (qK K : ℝ)^l * p^2) ≤
      (((qK K : ℝ)^r / Iq K r)^2 * ((b+r : ℕ) : ℝ) * C₀ / p^2) / (qK K : ℝ)^((z/2)/2) := by
  refine (axisOne_joint_ray_bucket_variance S g E data hs hsq hh hb hD hC hI hp).trans ?_
  rw [div_eq_mul_one_div _ ((qK K : ℝ)^((z/2)/2))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hq := variance_q_pos K
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  have hq1 : 1 ≤ (qK K : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  exact pow_le_pow_right₀ hq1 (axisOne_bucket_exponent_aux hD hm hS hsmall hmLower hgap)

end Joint

end SuperPolyChar2.Gap

namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a Part63
open Part36b1b GoldbachF2tExp2CorrAux.Part29b Part53RayPrime Part53RayEuler Part53RayPolynomial Part53RaySeries
open scoped Classical
noncomputable section
noncomputable local instance AxisOneBesselfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance AxisOneBesselfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {s Q h Δ g : K[X]} {J t w m δ r k l d b n z : ℕ} {Γ : Type*}

set_option maxHeartbeats 4000000 in
structure AxisOneBandGeometry (s Q h Δ g : K[X]) (r k m l t : ℕ) (Γ : Type*)
    (S : Finset (RayLabel Δ r Γ)) where
  R : K[X]
  c : K
  δ : ℕ
  w : ℕ
  hR : R.Monic
  hg : g.Monic
  hδ : Δ.natDegree + δ = r + extra
  hmod : g * R = s * Q * Δ * C c
  hlen : t+w = R.natDegree + m + δ
  row : RayAxis Δ r → (Γ × degreeLT K m ≃ MonicDegK K k)
  hrow : ∀ b i z, (row b (i,z)).val = (row b (i,0)).val + Δ * z.val
  a : K[X] → K[X]
  e : K[X] → K[X]
  hm : ∀ i ∈ S, IsMonicOfDegree i.2.1 l
  hc : ∀ i ∈ S, IsCoprime i.1.val.1 i.2.1
  hπ : ∀ i ∈ S, ¬ i.1.val.1 ∣ s^2 * Q * h
  hM : ∀ i ∈ S, IsCoprime (s^2 * Q * i.2.1) h
  hlift : ∀ i ∈ S, i.2.1 * e i.2.1 = s^2 * Q * a i.2.1 + h
  quotient : ∀ i ∈ S, ∃ P : ResidualMonic R (t+w),
    longConductor i.1.val.1 s Q (e i.2.1) (row i.1 (i.2.2,0)).val = g * P.val.val

namespace AxisOneBandGeometry
variable {S : Finset (RayLabel Δ r Γ)}

set_option maxHeartbeats 4000000 in
def error (B : AxisOneBandGeometry s Q h Δ g r k m l t Γ S)
    (ρ : Fin J → ℕ) (i : RayLabel Δ r Γ) : ℂ :=
  (∑ z : degreeLT K m, axisDivisorCount ρ (s * Q * Δ)
    (longConductor i.1.val.1 s Q (B.e i.2.1) (B.row i.1 (i.2.2,z)).val)) /
      (qK K : ℂ)^m - compactAxisPrincipal ρ (s * Q * Δ) B.R B.δ m B.w

set_option maxHeartbeats 4000000 in
theorem hayes_budget (B : AxisOneBandGeometry s Q h Δ g r k m l t Γ S)
    (_hr : 0 < r) (hd : d+r+extra ≤ t) (hD : Q.natDegree + 2*s.natDegree = d)
    {v : ℕ} (hv : t < 2*(J*v)) :
    (B.R.natDegree : ℝ) + B.δ + 1 + (s*Q*Δ).natDegree ≤ (4*(J:ℝ))*v := by
  have hn : s * Q * Δ * C B.c ≠ 0 := by rw [← B.hmod]; exact (B.hg.mul B.hR).ne_zero
  obtain ⟨hn',hc⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hsQ,hΔ⟩ := mul_ne_zero_iff.mp hn'
  obtain ⟨hs,hQ⟩ := mul_ne_zero_iff.mp hsQ
  have he := congrArg natDegree B.hmod
  rw [natDegree_mul B.hg.ne_zero B.hR.ne_zero, natDegree_mul hn' hc, natDegree_C] at he
  have hf : (s * Q * Δ).natDegree = s.natDegree + Q.natDegree + Δ.natDegree := by
    rw [natDegree_mul hsQ hΔ, natDegree_mul hs hQ]
  have hδ := B.hδ
  have hnum : B.R.natDegree + B.δ + 1 + (s*Q*Δ).natDegree ≤ 4*(J*v) := by omega
  rw [mul_assoc (4:ℝ) (J:ℝ) (v:ℝ)]
  exact_mod_cast hnum

set_option maxHeartbeats 4000000 in
def toAxisOneRayBucket (B : AxisOneBandGeometry s Q h Δ g r k m l t Γ S)
    (H : HayesSqrtRoots K) (ρ : Fin J → ℕ) (ht : (∑ i, ρ i) = t)
    (hρ : ∀ i, 0 < ρ i ∧ t < 2*(J*ρ i))
    (hr : 0 < r) (hd : d+r+extra ≤ t) (hD : Q.natDegree + 2*s.natDegree = d) :
    AxisOneRayBucket s Q h Δ g r k m l t Γ S (B.error ρ) (((4*(J:ℝ))^J)^2) := by
  letI := residualRayFintype B.hR B.δ
  letI := axisDualFintype (ResidualRay B.R B.δ)
  let y (i : RayLabel Δ r Γ) : ResidualRay B.R B.δ :=
    if hi : i ∈ S then residualPoint B.δ (B.quotient i hi).choose else 1
  have hl (i) (hi : i ∈ S) :
      ∃ P : MonicDegK K (t+B.w),
        longConductor i.1.val.1 s Q (B.e i.2.1) (B.row i.1 (i.2.2,0)).val = g * P.val ∧
        axisRayData B.R B.δ P = ((y i).1.val,(y i).2) := by
    refine ⟨(B.quotient i hi).choose.val, (B.quotient i hi).choose_spec, ?_⟩
    unfold y
    rw [dite_eq_left hi]
    rfl
  refine {
    R := B.R, c := B.c, δ := B.δ, w := B.w, hR := B.hR, hg := B.hg, hδ := B.hδ,
    hmod := B.hmod, hlen := B.hlen, row := B.row, hrow := B.hrow,
    a := B.a, e := B.e, label := y, hm := B.hm, hc := B.hc, hπ := ?_,
    hlift := B.hlift, hlabel := hl, I := univ.erase 1, hn := fun _ hχ => (mem_erase.mp hχ).1,
    A := hayesWitness ρ (s * Q * Δ), U := (4*(J:ℝ))^J * (Real.sqrt (qK K))^t,
    hA := ?_, hU := ?_, hE := ?_ }
  · intro i hi
    have hπ := i.1.property.2.1.coprime_iff_not_dvd.mpr (B.hπ i hi)
    exact hπ.of_mul_right_left.of_mul_right_right.symm
  · intro χ hχ
    have hn : s * Q * Δ * C B.c ≠ 0 := by rw [← B.hmod]; exact (B.hg.mul B.hR).ne_zero
    have hbound := H.witness_bound B.hR (mul_ne_zero_iff.mp hn).1 ρ
      (fun i => (hρ i).1) (fun i => B.hayes_budget hr hd hD (hρ i).2) χ
      (mem_erase.mp hχ).1
    rwa [ht] at hbound
  · rw [mul_pow, pow_right_comm (Real.sqrt (qK K)), Real.sq_sqrt (by positivity)]
  · intro i hi
    obtain ⟨P,hP,hy⟩ := hl i hi
    have hz (z : degreeLT K m) :
        longConductor i.1.val.1 s Q (B.e i.2.1) (B.row i.1 (i.2.2,z)).val =
        g * P.val + s * Q * Δ * z.val := by
      rw [B.hrow, ← hP]
      unfold longConductor
      ring
    unfold error
    simp_rw [hz]
    exact compact_axis_nonprincipal B.hR B.hg B.hmod B.hlen P (y i) hy ρ ht

end AxisOneBandGeometry

section Joint

variable (S : ∀ Δ : degreeLT K r, Finset (RayLabel Δ.val r Γ))
    (f : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → K[X])
    (data : ∀ Δ, ∀ a ∈ (S Δ).image (f Δ),
       AxisOneBandGeometry s Q h Δ.val a r k m l t Γ ((S Δ).filter fun i => f Δ i = a))

set_option maxHeartbeats 4000000 in
def axisOneJointError (ρ : Fin J → ℕ) (Δ : degreeLT K r) (i : RayLabel Δ.val r Γ) : ℂ :=
  if hi : i ∈ S Δ then
    (data Δ (f Δ i) (mem_image_of_mem _ hi)).error ρ i else 0

set_option maxHeartbeats 4000000 in
theorem axisOneJointError_on (ρ : Fin J → ℕ) (Δ : degreeLT K r)
    (a : K[X]) (ha : a ∈ (S Δ).image (f Δ))
    (i : RayLabel Δ.val r Γ) (hi : i ∈ (S Δ).filter fun i => f Δ i = a) :
    axisOneJointError S f data ρ Δ i = (data Δ a ha).error ρ i := by
  obtain ⟨his,rfl⟩ := mem_filter.mp hi
  unfold axisOneJointError
  rw [dite_eq_left his]

set_option maxHeartbeats 4000000 in
theorem axisOne_joint_saving
    (H : HayesSqrtRoots K) (ρ : Fin J → ℕ) (ht : (∑ i, ρ i) = t)
    (hρ : ∀ i, 0 < ρ i ∧ t < 2*(J*ρ i))
    (hr : 0 < r) (hd : d+r+extra ≤ t)
    (hs : s*Q ≠ 0) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d)
    (hI : 0 < Iq K r) (hp : 0 < compactWitnessDensity ρ (s^2 * Q))
    (hm : 2*m + d + l + r + 1 = n+phase) (hS : 4*rise ≤ z)
    (hsmall : 2*b ≤ z) (hmLower : z ≤ m) (hgap : 3*d+z+1≤l+n+r) :
    (∑ Δ, ∑ i ∈ S Δ, ‖axisOneJointError S f data ρ Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^(r-phase) * (qK K : ℝ)^l *
          (compactWitnessDensity ρ (s^2 * Q))^2) ≤
      (((qK K : ℝ)^r / Iq K r)^2 * ((b+r : ℕ) : ℝ) * ((4*(J:ℝ))^J)^2 /
        (compactWitnessDensity ρ (s^2 * Q))^2) / (qK K : ℝ)^((z/2)/2) := by
  refine axisOne_joint_ray_bucket_variance_saving (k := k) (t := t) S f
    (axisOneJointError S f data ρ) ?_ hs hsq hh hb hD (sq_nonneg _) hI hp n z hm hS
    hsmall hmLower hgap
  intro Δ a ha
  let B := (data Δ a ha).toAxisOneRayBucket H ρ ht hρ hr hd (by rwa [hb])
  exact { B with hE := fun i hi =>
    (axisOneJointError_on S f data ρ Δ a ha i hi).trans (B.hE i hi) }

end Joint

set_option maxHeartbeats 4000000 in
omit [Fintype K] [CharP K 2] in
private theorem compact_axis_gcd_split {F H : K[X]} (hF : F.Monic) (hH : H.Monic)
    (hx : monicGcdK F H = g) :
    g.Monic ∧ (H /ₘ g).Monic ∧ g * (H /ₘ g) = H ∧
      (F /ₘ g).Monic ∧ F = g * (F /ₘ g) ∧ IsUnit (AdjoinRoot.mk (H /ₘ g) (F /ₘ g)) := by
  subst g
  obtain ⟨hg,hA,hB,hC,hcop⟩ := Part36b2a.coprime_quotient_by_monicGcdK (b := H) hF
  exact ⟨hg, Monic.of_mul_monic_left hg (hC ▸ hH), hC.symm, hA, hB,
    (Part46l4.unit_mk_iff _ _).mpr hcop⟩

set_option maxHeartbeats 4000000 in
theorem axisOne_geometry_of_rows
    (S : Finset (RayLabel Δ r Γ)) (hne : S.Nonempty)
    (row : RayAxis Δ r → (Γ × degreeLT K m ≃ MonicDegK K k))
    (hrow : ∀ b i z, (row b (i,z)).val = (row b (i,0)).val + Δ * z.val)
    (a e : K[X] → K[X]) (hs : s.Monic) (hQ : Q.Monic)
    (hΔ : Δ ≠ 0) (hdeg : Δ.natDegree < r)
    {u : ℕ} (hk : r+u=2*k+phase) (hrm : r+2*m=u+phase)
    (ht : t+g.natDegree ≤ s.natDegree + Q.natDegree + k + rise)
    (hm : ∀ i ∈ S, IsMonicOfDegree i.2.1 l)
    (hc : ∀ i ∈ S, IsCoprime i.1.val.1 i.2.1)
    (hπ : ∀ i ∈ S, ¬ i.1.val.1 ∣ s^2 * Q * h)
    (hM : ∀ i ∈ S, IsCoprime (s^2 * Q * i.2.1) h)
    (hlift : ∀ i ∈ S, i.2.1 * e i.2.1 = s^2 * Q * a i.2.1 + h)
    (he : ∀ i ∈ S, IsMonicOfDegree (e i.2.1+s^2*Q*reb K u)
      (2*s.natDegree+Q.natDegree+u+gapN))
    (hgcd : ∀ i ∈ S, monicGcdK
      (longConductor i.1.val.1 s Q (e i.2.1) (row i.1 (i.2.2,0)).val)
      (s * Q * Δ * C (s * Q * Δ).leadingCoeff⁻¹) = g) :
    ∃ G : AxisOneBandGeometry s Q h Δ g r k m l t Γ S,
      G.row = row ∧ G.e = e ∧ G.R = (s * Q * Δ * C (s * Q * Δ).leadingCoeff⁻¹) /ₘ g ∧
      G.δ = r + extra - Δ.natDegree ∧ G.w = s.natDegree + Q.natDegree + k + rise - g.natDegree - t := by
  have gz := gap_spec
  let D := s * Q * Δ
  let H := D * C D.leadingCoeff⁻¹
  let R := H /ₘ g
  let F (i : RayLabel Δ r Γ) :=
    longConductor i.1.val.1 s Q (e i.2.1) (row i.1 (i.2.2,0)).val
  have hn : D ≠ 0 := mul_ne_zero (hs.mul hQ).ne_zero hΔ
  have hH : H.Monic := monic_mul_leadingCoeff_inv hn
  have hHdeg : H.natDegree = s.natDegree + Q.natDegree + Δ.natDegree := by
    have hC : C D.leadingCoeff⁻¹ ≠ 0 := (mul_ne_zero_iff.mp hH.ne_zero).2
    unfold H
    rw [natDegree_mul hn hC, natDegree_C, Nat.add_zero]
    unfold D
    rw [natDegree_mul (hs.mul hQ).ne_zero hΔ, hs.natDegree_mul hQ]
  have hf (i : RayLabel Δ r Γ) (hi : i ∈ S) :
      IsMonicOfDegree (F i) (s.natDegree + Q.natDegree + k + rise) :=
    axisOne_full_conductor hs hQ i.1.property.1 (row i.1 (i.2.2,0)) hk (he i hi)
  obtain ⟨i₀,hi₀⟩ := hne
  obtain ⟨hg,hR,hmod,_⟩ := compact_axis_gcd_split (hf i₀ hi₀).monic hH (hgcd i₀ hi₀)
  have hr : g.natDegree + R.natDegree = H.natDegree :=
    (hg.natDegree_mul hR).symm.trans (congrArg natDegree hmod)
  let δ := r + extra - Δ.natDegree
  let w := s.natDegree + Q.natDegree + k + rise - g.natDegree - t
  refine ⟨{
    R := R, c := D.leadingCoeff⁻¹, δ := δ, w := w,
    hR := hR, hg := hg, hδ := by unfold δ; omega, hmod := hmod,
    hlen := by unfold w δ; omega, row := row, hrow := hrow, a := a, e := e,
    hm := hm, hc := hc, hπ := hπ, hM := hM, hlift := hlift, quotient := ?_ },rfl,rfl,rfl,rfl,rfl⟩
  intro i hi
  obtain ⟨_,_,_,hY,heq,hu⟩ := compact_axis_gcd_split (hf i hi).monic hH (hgcd i hi)
  have hdegY : (F i /ₘ g).natDegree = t+w := by
    have hsum : g.natDegree + (F i /ₘ g).natDegree = s.natDegree + Q.natDegree + k + rise :=
      (hg.natDegree_mul hY).symm.trans ((congrArg natDegree heq.symm).trans (hf i hi).natDegree_eq)
    unfold w
    omega
  exact ⟨⟨⟨F i /ₘ g,hY,hdegY⟩,hu⟩, heq⟩


end
end SuperPolyChar2.Gap
