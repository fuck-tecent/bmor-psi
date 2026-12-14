import Conjectures.Goldbach.F2tChar2StrongGoldbach.Part27b1ACauchySchwarzAndCongrFq
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series03
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series05
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series07
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series10
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series11
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series14
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series16
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series17

-- Adapted for this bundle from SuperPolyChar2.Part63RayBucketVariance. See entry for licenses and changes.
section Part63RayBucketVariance
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
private theorem variance_q_pos (K : Type*) [Field K] [Fintype K] :
    0 < (qK K : ℝ) := by
  exact_mod_cast (show 0 < qK K from Fintype.card_pos)

set_option maxHeartbeats 4000000 in
theorem monic_bucket_mass_le (G : Finset K[X]) (B : ℕ)
    (hG : ∀ g ∈ G, g.Monic ∧ g.natDegree < B) :
    (∑ g ∈ G, 1 / (qK K : ℝ)^g.natDegree) ≤ (B : ℝ) := by
  have hq := variance_q_pos K
  have hmap : ∀ g ∈ G, g.natDegree ∈ range B :=
    fun g hg => mem_range.mpr (hG g hg).2
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ _j ∈ range B, (1 : ℝ) := by
      apply sum_le_sum
      intro j _
      let T := G.filter (fun g => g.natDegree = j)
      have hc : T.card ≤ qK K ^ j := by
        let f (g : ↥T) : MonicDegK K j :=
          ⟨g.val, (hG g.val (mem_filter.mp g.property).1).1, (mem_filter.mp g.property).2⟩
        have hf : Function.Injective f := by
          intro a b he
          exact Subtype.ext (congrArg (fun y : MonicDegK K j => y.val) he)
        simpa only [Fintype.card_coe, card_monicDegK] using Fintype.card_le_of_injective f hf
      have he : (∑ g ∈ T, 1 / (qK K : ℝ)^g.natDegree) =
          ∑ _g ∈ T, 1 / (qK K : ℝ)^j := by
        apply sum_congr rfl
        intro g hg
        rw [(mem_filter.mp hg).2]
      rw [he, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_iff₀
        (pow_pos hq _), one_mul]
      exact_mod_cast hc
    _ = _ := by simp

set_option maxHeartbeats 4000000 in
theorem joint_bucket_sum_le {r b : ℕ} {X : degreeLT K r → Type*}
    (S : ∀ Δ, Finset (X Δ)) (g : ∀ Δ, X Δ → K[X])
    (E : ∀ Δ, X Δ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ Δ, ∀ i ∈ S Δ, (g Δ i).Monic ∧ (g Δ i).natDegree < b+r)
    (hbucket : ∀ Δ, ∀ a ∈ (S Δ).image (g Δ),
      (∑ i ∈ (S Δ).filter (fun i => g Δ i = a), ‖E Δ i‖^2) ≤
        B * (1 / (qK K : ℝ)^a.natDegree)) :
    (∑ Δ, ∑ i ∈ S Δ, ‖E Δ i‖^2) ≤ (qK K : ℝ)^r * (B * ((b+r : ℕ) : ℝ)) := by
  calc
    _ ≤ ∑ _Δ : degreeLT K r, B * ((b+r : ℕ) : ℝ) := by
      apply sum_le_sum
      intro Δ _
      let G := (S Δ).image (g Δ)
      have hmap : ∀ i ∈ S Δ, g Δ i ∈ G := fun i hi => mem_image_of_mem _ hi
      rw [← sum_fiberwise_of_maps_to hmap]
      refine (sum_le_sum (hbucket Δ)).trans ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hB
      apply monic_bucket_mass_le
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact hg Δ i hi
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, card_degreeLTK, Nat.cast_pow]

set_option maxHeartbeats 4000000 in
theorem joint_bucket_scale {q C p N Y : ℝ} (d b l r m ν : ℕ)
    (hq : 0 < q) (hN : 0 < N) (hp : 0 < p)
    (hY : Y ≤ q^r *
        (C * q^(ν + d + (r-1)) / q^(b+m) * ((b+r : ℕ) : ℝ))) :
    Y / (N^2 * q^(r-1) * q^l * p^2) ≤
      ((q^r / N)^2 * ((b+r : ℕ) : ℝ) * C / p^2) * (q^(d+ν) / q^(b+l+r+m)) := by
  refine (div_le_div_of_nonneg_right hY (by positivity : 0 ≤ N^2 * q^(r-1) * q^l * p^2)).trans_eq ?_
  simp only [pow_add]
  field_simp

set_option maxHeartbeats 4000000 in
theorem joint_bucket_exponent {d b l r m n s D : ℕ}
    (hD : D + 2*b = d) (hm : 2*m + d + l + r = n+1)
    (hsmall : 2*b ≤ s) (hmLower : s ≤ m) (hgap : 3*d + s ≤ l+n+r+1) :
    d + (r+l-D) + s/2 ≤ b+l+r+m := by
  have h := bessel_exponent_negative d l n r b m s
    (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

variable [CharP K 2]

structure AxisRayBucket (s Q h Δ g : K[X]) (r k m l t : ℕ) (Γ : Type*)
    (S : Finset (RayLabel Δ r Γ)) (E : RayLabel Δ r Γ → ℂ) (C₀ : ℝ) where
  R : K[X]
  c : K
  δ : ℕ
  w : ℕ
  hR : R.Monic
  hg : g.Monic
  hδ : Δ.natDegree + δ = r-1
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

namespace AxisRayBucket
variable {s Q h Δ g : K[X]} {r k m l t d b : ℕ} {Γ : Type*}
  {S : Finset (RayLabel Δ r Γ)} {E : RayLabel Δ r Γ → ℂ} {C₀ : ℝ}

set_option maxHeartbeats 4000000 in
theorem gcd_dvd (B : AxisRayBucket s Q h Δ g r k m l t Γ S E C₀)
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
theorem degree_budget (B : AxisRayBucket s Q h Δ g r k m l t Γ S E C₀)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d) :
    t+B.w + g.natDegree + b = d + (r-1) + m := by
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
theorem variance (B : AxisRayBucket s Q h Δ g r k m l t Γ S E C₀)
    (hs : s*Q ≠ 0) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d) :
    (∑ i ∈ S, ‖E i‖^2) ≤
      C₀ * (qK K : ℝ)^((r+l-Q.natDegree) + d + (r-1)) / (qK K : ℝ)^(b+m)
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
  have he : ν+t+B.w+(b+m)+g.natDegree=ν+d+(r-1)+m+m := by omega
  calc
    _ = C₀ * (qK K : ℝ)^(ν+t+B.w+(b+m)+g.natDegree) := by simp only [pow_add]; ring
    _ = _ := by rw [he]; simp only [pow_add]; ring

end AxisRayBucket

section Joint
variable {s Q h : K[X]} {r k m l t d b : ℕ} {Γ : Type*} {C₀ p : ℝ}

set_option maxHeartbeats 4000000 in
theorem joint_ray_bucket_variance
    (S : ∀ Δ : degreeLT K r, Finset (RayLabel Δ.val r Γ))
    (g : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → K[X])
    (E : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → ℂ)
    (data : ∀ Δ, ∀ a ∈ (S Δ).image (g Δ),
      AxisRayBucket s Q h Δ.val a r k m l t Γ
        ((S Δ).filter fun i => g Δ i = a) (E Δ) C₀)
    (hs : s*Q ≠ 0) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d)
    (hC : 0 ≤ C₀) (hI : 0 < Iq K r) (hp : 0 < p) :
    (∑ Δ, ∑ i ∈ S Δ, ‖E Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^(r-1) * (qK K : ℝ)^l * p^2) ≤
      (((qK K : ℝ)^r / Iq K r)^2 * ((b+r : ℕ) : ℝ) * C₀ / p^2) *
        ((qK K : ℝ)^(d+(r+l-Q.natDegree)) / (qK K : ℝ)^(b+l+r+m)) := by
  have hq := variance_q_pos K
  have hI' : 0 < (Iq K r : ℝ) := by exact_mod_cast hI
  refine joint_bucket_scale (C := C₀) d b l r m (r+l-Q.natDegree) hq hI' hp ?_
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
theorem joint_ray_bucket_variance_saving
    (S : ∀ Δ : degreeLT K r, Finset (RayLabel Δ.val r Γ))
    (g : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → K[X])
    (E : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → ℂ)
    (data : ∀ Δ, ∀ a ∈ (S Δ).image (g Δ),
      AxisRayBucket s Q h Δ.val a r k m l t Γ
        ((S Δ).filter fun i => g Δ i = a) (E Δ) C₀)
    (hs : s*Q ≠ 0) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d)
    (hC : 0 ≤ C₀) (hI : 0 < Iq K r) (hp : 0 < p)
    (n z : ℕ) (hm : 2*m + d + l + r = n+1)
    (hsmall : 2*b ≤ z) (hmLower : z ≤ m) (hgap : 3*d + z ≤ l+n+r+1) :
    (∑ Δ, ∑ i ∈ S Δ, ‖E Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^(r-1) * (qK K : ℝ)^l * p^2) ≤
      (((qK K : ℝ)^r / Iq K r)^2 * ((b+r : ℕ) : ℝ) * C₀ / p^2) / (qK K : ℝ)^(z/2) := by
  refine (joint_ray_bucket_variance S g E data hs hsq hh hb hD hC hI hp).trans ?_
  rw [div_eq_mul_one_div _ ((qK K : ℝ)^(z/2))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hq := variance_q_pos K
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  have hq1 : 1 ≤ (qK K : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  exact pow_le_pow_right₀ hq1 (joint_bucket_exponent hD hm hsmall hmLower hgap)

end Joint

end SuperPolyChar2.Part63

end Part63RayBucketVariance

-- Adapted for this bundle from SuperPolyChar2.Part63LowDiagonalWitnessCRT. See entry for licenses and changes.
section Part63LowDiagonalWitnessCRT
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part32a
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_affine_dvd {P L : K[X]} (hc : IsCoprime L P) (e : K[X]) :
    ∃ b : K[X], ∀ X : K[X], P ∣ L*X+e ↔ P ∣ X+b := by
  obtain ⟨a,b,h⟩ := hc
  refine ⟨a*e,?_⟩
  intro X
  constructor
  · intro hx
    have he : X + a*e = a*(L*X+e)+P*(b*X) := by linear_combination -X*h
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_right ..)
  · intro hx
    have he : L*X+e = L*(X+a*e)+P*(b*e) := by linear_combination -e*h
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_right ..)

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_two_witness_residue {P Q L N : K[X]}
    (hpq : IsCoprime P Q) (hp : IsCoprime L P) (hq : IsCoprime N Q) (e f : K[X]) :
    ∃ b : K[X], ∀ X : K[X], (P ∣ L*X+e ∧ Q ∣ N*X+f) ↔ P*Q ∣ X+b := by
  obtain ⟨c,hc⟩ := compactLow_affine_dvd hp e
  obtain ⟨d,hd⟩ := compactLow_affine_dvd hq f
  have he₀ := hpq
  obtain ⟨a,b,he⟩ := he₀
  let z := a*P*d+b*Q*c
  have h₀ : z = c+P*(a*(d-c)) := by dsimp only [z]; linear_combination c*he
  have h₁ : z = d+Q*(b*(c-d)) := by dsimp only [z]; linear_combination d*he
  refine ⟨z,?_⟩
  intro X
  rw [hc,hd]
  constructor
  · rintro ⟨hP,hQ⟩
    apply hpq.mul_dvd
    · rw [h₀,← add_assoc]
      exact dvd_add hP (dvd_mul_right ..)
    · rw [h₁,← add_assoc]
      exact dvd_add hQ (dvd_mul_right ..)
  · intro h
    have hP : P ∣ X+z := (dvd_mul_right P Q).trans h
    have hQ : Q ∣ X+z := (dvd_mul_left Q P).trans h
    constructor
    · rw [h₀,← add_assoc] at hP
      simpa using dvd_sub hP (dvd_mul_right P (a*(d-c)))
    · rw [h₁,← add_assoc] at hQ
      simpa using dvd_sub hQ (dvd_mul_right Q (b*(c-d)))

set_option maxHeartbeats 4000000 in
theorem compactLow_two_witness_CRT {m : ℕ} {P Q L N : K[X]}
    (hmP : P.Monic) (hmQ : Q.Monic)
    (hpq : IsCoprime P Q) (hp : IsCoprime L P) (hq : IsCoprime N Q)
    (hfit : P.natDegree+Q.natDegree ≤ m) (e f : K[X]) :
    (𝔼 x : degreeLT K m, if P ∣ L*x.val+e ∧ Q ∣ N*x.val+f then (1:ℝ) else 0) =
      1/(qK K:ℝ)^(P.natDegree+Q.natDegree) := by
  obtain ⟨b,hb⟩ := compactLow_two_witness_residue hpq hp hq e f
  simp only [hb,expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,card_univ]
  have hPQm := hmP.mul hmQ
  have hPQn := hmP.natDegree_mul hmQ
  have hh := Part33a.card_degreeLTK_ap_dvd (N := m) (C := b) hPQm
    (isCoprime_one_left : IsCoprime (1 : K[X]) (P*Q)) (by omega)
  simp only [one_mul,hPQn] at hh
  rw [hh,card_degreeLTK]
  push_cast
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hpow : (qK K:ℝ)^m =
      (qK K:ℝ)^(m-(P.natDegree+Q.natDegree))*(qK K:ℝ)^(P.natDegree+Q.natDegree) := by
    rw [← pow_add,Nat.sub_add_cancel hfit]
  rw [hpow]
  field_simp

set_option maxHeartbeats 4000000 in
def compactLowWitnessPool (ρ : ℕ) (D M : K[X]) : Finset K[X] :=
  lowDiagonalWitnessSet (monicIrredFinsetK K ρ) D M

set_option maxHeartbeats 4000000 in
def compactLowWitnessCount (S : Finset K[X]) (F : K[X]) : ℝ :=
  ∑ P ∈ S, if P ∣ F then 1 else 0

set_option maxHeartbeats 4000000 in
def compactLowWitnessDensity (ρ : ℕ) (D M : K[X]) : ℝ :=
  ((compactLowWitnessPool ρ D M).card:ℝ)/(qK K:ℝ)^ρ

set_option maxHeartbeats 4000000 in
theorem compactLowWitnessPool_spec {P D M : K[X]} {ρ : ℕ} :
    P ∈ compactLowWitnessPool ρ D M ↔
      P.Monic ∧ Irreducible P ∧ P.natDegree = ρ ∧ ¬ P ∣ D*M := by
  rw [compactLowWitnessPool,mem_lowDiagonalWitnessSet,mem_monicIrredFinsetK]
  tauto

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_witness_slope_coprime {P L Δ D M : K[X]} (hp : Irreducible P)
    (hP : ¬ P ∣ D*M) (hL : L ∣ D*M) (hΔ : Δ ≠ 0) (hg : Δ.natDegree < P.natDegree) :
    IsCoprime (L*Δ) P := by
  apply IsCoprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  rcases hp.prime.dvd_or_dvd h with h | h
  · exact hP (h.trans hL)
  · exact (not_le_of_gt hg) (natDegree_le_of_dvd h hΔ)

set_option maxHeartbeats 4000000 in
theorem compactLow_pair_label_expect {m ρ σ : ℕ} {D M L N Δ : K[X]}
    (hL : L ∣ D*M) (hN : N ∣ D*M) (hΔ : Δ ≠ 0) (hρ : Δ.natDegree < ρ)
    (hσ : Δ.natDegree < σ) (hne : ρ ≠ σ) (hfit : ρ+σ ≤ m) (e f : K[X]) :
    (𝔼 x : degreeLT K m,
      (compactLowWitnessCount (compactLowWitnessPool ρ D M) (L*Δ*x.val+e)) *
      (compactLowWitnessCount (compactLowWitnessPool σ D M) (N*Δ*x.val+f))) =
        compactLowWitnessDensity ρ D M * compactLowWitnessDensity σ D M := by
  let S := compactLowWitnessPool ρ D M
  let T := compactLowWitnessPool σ D M
  have hs :
      (𝔼 x : degreeLT K m, compactLowWitnessCount S (L*Δ*x.val+e) *
        compactLowWitnessCount T (N*Δ*x.val+f)) =
          ∑ P ∈ S, ∑ Q ∈ T, 𝔼 x : degreeLT K m,
            if P ∣ L*Δ*x.val+e ∧ Q ∣ N*Δ*x.val+f then (1:ℝ) else 0 := by
    unfold compactLowWitnessCount
    simp only [sum_mul_sum,expect_sum_comm]
    apply sum_congr rfl
    intro P _
    apply sum_congr rfl
    intro Q _
    apply expect_congr rfl
    intro X _
    by_cases hP : P ∣ L*Δ*X.val+e <;> by_cases hQ : Q ∣ N*Δ*X.val+f <;> simp [hP,hQ]
  calc
    _ = _ := hs
    _ = ∑ P ∈ S, ∑ Q ∈ T, 1/(qK K:ℝ)^(ρ+σ) := by
      apply sum_congr rfl
      intro P hp
      apply sum_congr rfl
      intro Q hq
      obtain ⟨hmP,hP,hdP,hPd⟩ := compactLowWitnessPool_spec.mp hp
      obtain ⟨hmQ,hQ,hdQ,hQd⟩ := compactLowWitnessPool_spec.mp hq
      have hc : IsCoprime P Q := hP.coprime_iff_not_dvd.mpr fun h =>
        hne (hdP.symm.trans ((congrArg natDegree
          (eq_of_monic_of_associated hmP hmQ (hP.associated_of_dvd hQ h))).trans hdQ))
      rw [compactLow_two_witness_CRT hmP hmQ hc
        (compactLow_witness_slope_coprime hP hPd hL hΔ (hdP ▸ hρ))
        (compactLow_witness_slope_coprime hQ hQd hN hΔ (hdQ ▸ hσ))
        (by omega) e f,hdP,hdQ]
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,compactLowWitnessDensity]
      rw [pow_add,div_mul_div_comm]
      simp only [mul_one,← mul_div_assoc]
      rfl

set_option maxHeartbeats 4000000 in
private theorem compactLow_axisDet_deg_lt [CharP K 2] {π τ : K[X]} {r : ℕ}
    (hr : 0< r) (hπ : π.natDegree = r) (hτ : τ.natDegree = r) :
    (axisDet π τ).natDegree < r := by
  have hd : axisDet π τ = split1K (π*τ) := (axisD_eq π τ).symm
  rw [hd]
  by_cases hz : split1K (π*τ) = 0
  · simpa only [hz,Polynomial.natDegree_zero] using hr
  by_contra! hbig
  have hprod := Polynomial.natDegree_mul_le (p := π) (q := τ)
  have hzero : (split1K (π*τ)).coeff (split1K (π*τ)).natDegree = 0 := by
    rw [coeff_split1K,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
  rw [Polynomial.coeff_natDegree] at hzero
  exact (Polynomial.leadingCoeff_ne_zero.mpr hz) hzero

set_option maxHeartbeats 4000000 in
def compactLowConductorWitness [CharP K 2] (ρ σ : ℕ)
    (D M s₀ Q₀ a₀ s₁ Q₁ a₁ π U : K[X]) : ℝ :=
  compactLowWitnessCount (compactLowWitnessPool ρ D M) (longConductor π s₀ Q₀ a₀ U) *
    compactLowWitnessCount (compactLowWitnessPool σ D M) (longConductor π s₁ Q₁ a₁ U)

set_option maxHeartbeats 4000000 in
theorem compactLow_conductor_label_expect [CharP K 2] {m ρ σ : ℕ}
    {D M s₀ Q₀ s₁ Q₁ Δ : K[X]}
    (hM : M = s₀^2*Q₀) (hD : D = s₁^2*Q₁)
    (hΔ : Δ ≠ 0) (hρ : Δ.natDegree < ρ) (hσ : Δ.natDegree < σ)
    (hne : ρ ≠ σ) (hfit : ρ+σ ≤ m) (π a₀ a₁ U : K[X]) :
    (𝔼 x : degreeLT K m,
      compactLowConductorWitness ρ σ D M s₀ Q₀ a₀ s₁ Q₁ a₁ π (U+Δ*x.val)) =
        compactLowWitnessDensity ρ D M * compactLowWitnessDensity σ D M := by
  have hL : s₀*Q₀ ∣ D*M := ⟨D*s₀,by rw [hM]; ring⟩
  have hN : s₁*Q₁ ∣ D*M := ⟨s₁*M,by rw [hD]; ring⟩
  calc
    _ = 𝔼 x : degreeLT K m,
        (compactLowWitnessCount (compactLowWitnessPool ρ D M)
          ((s₀*Q₀)*Δ*x.val+(s₀*Q₀*U+axisD (π*Q₀) a₀))) *
        (compactLowWitnessCount (compactLowWitnessPool σ D M)
          ((s₁*Q₁)*Δ*x.val+(s₁*Q₁*U+axisD (π*Q₁) a₁))) := by
      apply expect_congr rfl
      intro X _
      simp only [compactLowConductorWitness,longConductor]
      rw [show s₀*Q₀*(U+Δ*X.val)+axisD (π*Q₀) a₀ =
        s₀*Q₀*Δ*X.val+(s₀*Q₀*U+axisD (π*Q₀) a₀) by ring,
        show s₁*Q₁*(U+Δ*X.val)+axisD (π*Q₁) a₁ =
        s₁*Q₁*Δ*X.val+(s₁*Q₁*U+axisD (π*Q₁) a₁) by ring]
    _ = _ := compactLow_pair_label_expect hL hN hΔ hρ hσ hne hfit _ _

set_option maxHeartbeats 4000000 in
theorem compactLow_full_expect (a : ℕ) (f : MonicDegK K a → ℝ) :
    (𝔼 Z : MonicDegK K a, f Z) = (∑ Z : MonicDegK K a, f Z)/(qK K:ℝ)^a := by
  rw [expect_eq_sum_div_card,card_univ,card_monicDegK,Nat.cast_pow]

set_option maxHeartbeats 4000000 in
theorem compactLow_full_axis_pair [CharP K 2] {a m r ρ σ : ℕ}
    {π τ D M s₀ Q₀ s₁ Q₁ : K[X]}
    (hp : IsMonicOfDegree π r) (ht : IsMonicOfDegree τ r)
    (hπ : Irreducible π) (hτ : Irreducible τ) (hpτ : π ≠ τ)
    (hr : 0 < r) (hm : r+2*m = a+1)
    (hM : M = s₀^2*Q₀) (hD : D = s₁^2*Q₁)
    (hρ : r ≤ ρ) (hσ : r ≤ σ) (hne : ρ ≠ σ) (hfit : ρ+σ ≤ m)
    (a₀ a₁ : K[X]) :
    let F π U := compactLowConductorWitness ρ σ D M s₀ Q₀ a₀ s₁ Q₁ a₁ π U
    let C := compactLowWitnessDensity ρ D M * compactLowWitnessDensity σ D M
    (𝔼 Z : MonicDegK K a, F π (axisD π Z.val)) = C ∧
    (𝔼 Z : MonicDegK K a, F τ (axisD τ Z.val)) = C ∧
    (𝔼 Z : MonicDegK K a, (F π (axisD π Z.val)-C) * (F τ (axisD τ Z.val)-C)) = 0 := by
  intro F C
  obtain ⟨_,hcov⟩ := axisD_matched_covariance hp ht hπ hτ hpτ hr hm
  have hΔ := axisDet_ne_zero_of_monic_irred_ne hp.monic hπ ht.monic hτ hpτ
  have hd := compactLow_axisDet_deg_lt hr hp.natDegree_eq ht.natDegree_eq
  have hu : (univ : Finset (degreeLT K m)).Nonempty := ⟨0,mem_univ _⟩
  have hz : (univ : Finset (MonicDegK K a)).Nonempty :=
    ⟨⟨X^a,(monic_X (R := K)).pow _,by simp⟩,mem_univ _⟩
  have hlabel (p U : K[X]) :
      (𝔼 x : degreeLT K m, (F p (U+axisDet π τ*x.val)-C)) = 0 := by
    rw [expect_sub_distrib,expect_const hu]
    unfold F C
    rw [compactLow_conductor_label_expect hM hD hΔ (hd.trans_le hρ)
      (hd.trans_le hσ) hne hfit,sub_self]
  have hcπ (g : K[X] → ℝ) :
      (𝔼 Z : MonicDegK K a, (F π (axisD π Z.val)-C) * (g (axisD τ Z.val)-C)) = 0 := by
    rw [hcov]
    apply expect_eq_zero
    intro l _
    rw [hlabel,zero_mul]
  have hcτ (f : K[X] → ℝ) :
      (𝔼 Z : MonicDegK K a, (f (axisD π Z.val)-C) * (F τ (axisD τ Z.val)-C)) = 0 := by
    rw [hcov]
    apply expect_eq_zero
    intro l _
    rw [hlabel,mul_zero]
  have hc1 : C+1-C=1 := by ring
  refine ⟨?_,?_,hcπ (F τ)⟩
  · have h := hcπ (fun _ => C+1)
    rw [show (𝔼 Z : MonicDegK K a, (F π (axisD π Z.val)-C)*(C+1-C)) =
      (𝔼 Z : MonicDegK K a, F π (axisD π Z.val))-C by
      simp only [hc1,mul_one,expect_sub_distrib, expect_const hz]] at h
    exact sub_eq_zero.mp h
  · have h := hcτ (fun _ => C+1)
    rw [show (𝔼 Z : MonicDegK K a, (C+1-C)*(F τ (axisD τ Z.val)-C)) =
      (𝔼 Z : MonicDegK K a, F τ (axisD τ Z.val))-C by
      simp only [hc1,one_mul,expect_sub_distrib, expect_const hz]] at h
    exact sub_eq_zero.mp h

omit [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem compactLow_right_row_zero [CharP K 2] {M h : K[X]}
    (hM : M.Monic) (hd : h.degree < M.degree) :
    h %ₘ M = h ∧ ((1 : K[X])*(h %ₘ M)+h) /ₘ M = 0 := by
  exact ⟨(modByMonic_eq_self_iff hM).mpr hd,(lowDiagonal_left_one_exact_charTwo hM hd).2⟩

set_option maxHeartbeats 4000000 in
theorem compactLow_unmasked_variance [CharP K 2] {a m r ρ σ : ℕ}
    {D M s₀ Q₀ s₁ Q₁ : K[X]} (Axes : Finset K[X]) (hAxes : Axes.Nonempty)
    (hP : ∀ π ∈ Axes, IsMonicOfDegree π r ∧ Irreducible π)
    (hr : 0 < r) (hm : r+2*m = a+1)
    (hM : M = s₀^2*Q₀) (hD : D = s₁^2*Q₁)
    (hρ : r ≤ ρ) (hσ : r ≤ σ) (hne : ρ ≠ σ) (hfit : ρ+σ ≤ m)
    (hC : compactLowWitnessDensity ρ D M * compactLowWitnessDensity σ D M ≠ 0)
    (a₀ a₁ : K[X]) :
    let W (π : K[X]) (Z : MonicDegK K a) :=
      compactLowConductorWitness ρ σ D M s₀ Q₀ a₀ s₁ Q₁ a₁ π (axisD π Z.val)
    let C := compactLowWitnessDensity ρ D M * compactLowWitnessDensity σ D M
    (𝔼 Z : MonicDegK K a, (axisWitness Axes C W Z-1)^2) =
      (∑ π ∈ Axes, 𝔼 Z : MonicDegK K a, (W π Z-C)^2) / ((Axes.card:ℝ)*C)^2 := by
  intro W C
  rw [axisWitness_variance Axes univ C W hAxes hC]
  have hzero : (∑ π ∈ Axes, ∑ τ ∈ Axes.erase π, 𝔼 Z : MonicDegK K a,
      (W π Z-C)*(W τ Z-C)) = 0 := by
    apply sum_eq_zero
    intro π hπ
    apply sum_eq_zero
    intro τ hτ
    obtain ⟨hnτ,hτ⟩ := mem_erase.mp hτ
    have h := compactLow_full_axis_pair (hP π hπ).1 (hP τ hτ).1
      (hP π hπ).2 (hP τ hτ).2 hnτ.symm hr hm hM hD hρ hσ hne hfit a₀ a₁
    exact h.2.2
  rw [hzero,add_zero]

end
end SuperPolyChar2.Part63

end Part63LowDiagonalWitnessCRT

-- Adapted for this bundle from SuperPolyChar2.Part32bGeneralAxisVdC. See entry for licenses and changes.
section Part32bGeneralAxisVdC
namespace SuperPolyChar2.Part32b

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1
open GoldbachF2tExp2CorrAux.Part27a3A
open GoldbachF2tExp2CorrAux.Part27b1A
open GoldbachF2tExp2CorrAux.Part27b1
open GoldbachF2tExp2CorrAux.Part29c1
open SuperPolyChar2.Part32a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
private theorem deltaOneR_mul {G : Type*} [Add G] (δ : G) (f g : G → ℝ) (x : G) :
    deltaOneR δ (fun y => f y * g y) x = deltaOneR δ f x * deltaOneR δ g x := by
  unfold deltaOneR; ring

set_option maxHeartbeats 4000000 in
private theorem deltaListR_mul {G : Type*} [Add G] (ds : List G) (f g : G → ℝ) (x : G) :
    deltaListR ds (fun y => f y * g y) x = deltaListR ds f x * deltaListR ds g x := by
  induction ds generalizing f g x with
  | nil => rfl
  | cons d ds ih =>
    simp only [deltaListR]
    have h1 : deltaOneR d (fun y => f y * g y) = fun y => deltaOneR d f y * deltaOneR d g y :=
      funext (fun y => deltaOneR_mul d f g y)
    rw [h1, ih]

set_option maxHeartbeats 4000000 in
private theorem deltaListR_abs_le_one {G : Type*} [Add G] (ds : List G) {f : G → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (x : G) : |deltaListR ds f x| ≤ 1 := by
  induction ds generalizing f x with
  | nil => exact hf x
  | cons d ds ih =>
    exact ih (fun y => by
      unfold deltaOneR; rw [abs_mul]
      exact (mul_le_mul (hf y) (hf (y + d)) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)) x

set_option maxHeartbeats 4000000 in
private theorem deltaListR_inv {G : Type*} [AddCommGroup G] (ds : List G) {Y : AddSubgroup G}
    {f : G → ℝ} (hinv : ∀ x y, y ∈ Y → f (x + y) = f x) (x y : G) (hy : y ∈ Y) :
    deltaListR ds f (x + y) = deltaListR ds f x := by
  induction ds generalizing f x with
  | nil => exact hinv x y hy
  | cons d ds ih =>
    refine ih (fun z w hw => ?_) x
    unfold deltaOneR
    rw [hinv z w hw, show z + w + d = (z + d) + w by abel, hinv (z + d) w hw]

set_option maxHeartbeats 4000000 in
theorem d_step_cs_direction_elim {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (steps : List (AddSubgroup G × (G → ℝ)))
    (habs : ∀ p ∈ steps, ∀ x, |p.2 x| ≤ 1)
    (hinv : ∀ p ∈ steps, ∀ x y, y ∈ p.1 → p.2 (x + y) = p.2 x)
    (Ylast : AddSubgroup G) (gLast M : G → ℝ)
    (hinvLast : ∀ x y, y ∈ Ylast → gLast (x + y) = gLast x) :
    let Ys := steps.map Prod.fst
    |(∑ x : G, M x * gLast x * (steps.map (fun p => p.2 x)).prod) / (Fintype.card G : ℝ)| ^
        (2 ^ steps.length) ≤
      (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
        ∑ us ∈ listProd Ys,
          (1 / (Fintype.card G : ℝ)) *
            ∑ x : G, |deltaListR us gLast x| *
              |(1 / (subgroupCard Ylast : ℝ)) *
                ∑ v ∈ Finset.univ.filter (· ∈ Ylast), deltaListR us M (x + v)| := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : Nonempty G := ⟨0⟩; exact_mod_cast Fintype.card_pos (α := G)
  have hYlast_pos : (0 : ℝ) < (subgroupCard Ylast : ℝ) := by exact_mod_cast subgroupCard_pos Ylast

  have hind : ∀ (n : ℕ) (l : List (AddSubgroup G × (G → ℝ))), l.length = n →
      (∀ p ∈ l, ∀ x, |p.2 x| ≤ 1) →
      (∀ p ∈ l, ∀ x y, y ∈ p.1 → p.2 (x + y) = p.2 x) →
      ∀ (F : G → ℝ),
      |(∑ x : G, F x * (l.map (fun p => p.2 x)).prod) / (Fintype.card G : ℝ)| ^ (2 ^ n) ≤
        ((l.map Prod.fst).map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ us ∈ listProd (l.map Prod.fst),
            |(∑ x : G, deltaListR us F x) / (Fintype.card G : ℝ)| := by
    intro n
    induction n with
    | zero =>
      intro l hlen _ _ F
      cases l with
      | nil => simp [listProd, deltaListR]
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro l hlen hl_abs hl_inv F
      cases l with
      | nil => simp at hlen
      | cons p l =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        have hp_abs := hl_abs p (List.mem_cons_self ..)
        have hp_inv := hl_inv p (List.mem_cons_self ..)
        have hl_abs' : ∀ q ∈ l, ∀ x, |q.2 x| ≤ 1 := fun q hq => hl_abs q (List.mem_cons_of_mem p hq)
        have hl_inv' : ∀ q ∈ l, ∀ x y, y ∈ q.1 → q.2 (x + y) = q.2 x := fun q hq => hl_inv q (List.mem_cons_of_mem p hq)
        have hrewrite : (∑ x : G, F x * ((p :: l).map (fun q => q.2 x)).prod) =
            ∑ x : G, p.2 x * (F x * (l.map (fun q => q.2 x)).prod) :=
          Finset.sum_congr rfl (fun x _ => by simp only [List.map_cons, List.prod_cons]; ring)
        have hstep := weightedSubgroupCS_step p.1 p.2 (fun x => F x * (l.map (fun q => q.2 x)).prod) hp_abs hp_inv
        rw [← hrewrite] at hstep
        have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
        rw [hpow, pow_mul]
        have hYpos : (0 : ℝ) < (subgroupCard p.1 : ℝ) := by exact_mod_cast subgroupCard_pos p.1
        have hne_p : (Finset.univ.filter (· ∈ p.1)).Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, p.1.zero_mem⟩⟩
        have hcard_p : ((Finset.univ.filter (· ∈ p.1)).card : ℝ) = (subgroupCard p.1 : ℝ) := rfl
        have hjen := avg_pow_two_pow_le (Finset.univ.filter (· ∈ p.1)) hne_p
          (fun δ => |(∑ x : G, deltaOneR δ (fun x => F x * (l.map (fun q => q.2 x)).prod) x) / (Fintype.card G : ℝ)|)
          (fun _ _ => abs_nonneg _) n
        rw [hcard_p] at hjen
        have hstep_pow : (|(∑ x : G, F x * ((p :: l).map (fun q => q.2 x)).prod) / (Fintype.card G : ℝ)| ^ 2) ^
            (2 ^ n) ≤
            (1 / (subgroupCard p.1 : ℝ)) *
              ∑ δ ∈ Finset.univ.filter (· ∈ p.1),
                |(∑ x : G, deltaOneR δ (fun x => F x * (l.map (fun q => q.2 x)).prod) x) /
                  (Fintype.card G : ℝ)| ^ (2 ^ n) := by
          calc _ ≤ ((1 / (subgroupCard p.1 : ℝ)) * ∑ δ ∈ Finset.univ.filter (· ∈ p.1),
                |(∑ x : G, deltaOneR δ (fun x => F x * (l.map (fun q => q.2 x)).prod) x) /
                  (Fintype.card G : ℝ)|) ^ (2 ^ n) :=
                pow_le_pow_left₀ (sq_nonneg _) hstep _
            _ = ((∑ δ ∈ Finset.univ.filter (· ∈ p.1),
                |(∑ x : G, deltaOneR δ (fun x => F x * (l.map (fun q => q.2 x)).prod) x) /
                  (Fintype.card G : ℝ)|) / (subgroupCard p.1 : ℝ)) ^ (2 ^ n) := by rw [one_div_mul_eq_div]
            _ ≤ _ := hjen.trans_eq (by rw [one_div_mul_eq_div])
        refine hstep_pow.trans ?_
        simp only [List.map_cons, List.prod_cons, sum_listProd_cons]
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun δ _ => ?_)
        have hprod_delta_list : ∀ (ls : List (AddSubgroup G × (G → ℝ))) (x : G),
            deltaOneR δ (fun y => (ls.map (fun q => q.2 y)).prod) x =
              ((ls.map (fun q => (q.1, deltaOneR δ q.2))).map (fun q => q.2 x)).prod := by
          intro ls; induction ls with
          | nil => intro x; simp [deltaOneR]
          | cons q ls' ihls => intro x; simp only [List.map_cons, List.prod_cons]; rw [deltaOneR_mul, ihls]
        have hprod_delta : ∀ x, deltaOneR δ (fun y => F y * (l.map (fun q => q.2 y)).prod) x =
            deltaOneR δ F x * ((l.map (fun q => (q.1, deltaOneR δ q.2))).map (fun q => q.2 x)).prod := by
          intro x; rw [deltaOneR_mul, hprod_delta_list]
        simp_rw [hprod_delta]
        have hl_abs_d : ∀ q ∈ l.map (fun q => (q.1, deltaOneR δ q.2)), ∀ x, |q.2 x| ≤ 1 := by
          intro q hq x; obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
          exact deltaListR_abs_le_one [δ] (hl_abs' q₀ hq₀) x
        have hl_inv_d : ∀ q ∈ l.map (fun q => (q.1, deltaOneR δ q.2)), ∀ x y, y ∈ q.1 → q.2 (x + y) = q.2 x := by
          intro q hq x y hy; obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
          exact deltaListR_inv [δ] (hl_inv' q₀ hq₀) x y hy
        have hih := ih (l.map (fun q => (q.1, deltaOneR δ q.2))) (by simp [hlen]) hl_abs_d hl_inv_d (deltaOneR δ F)
        have hfst_map : (l.map (fun q => (q.1, deltaOneR δ q.2))).map Prod.fst = l.map Prod.fst := by
          rw [List.map_map]; rfl
        rw [hfst_map] at hih
        exact hih
  have h1 := hind steps.length steps rfl habs hinv (fun x => M x * gLast x)
  have hprod_nn : 0 ≤ ((steps.map Prod.fst).map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun us _ => ?_)) hprod_nn)
  have hmul_eq : ∀ x, deltaListR us (fun y => M y * gLast y) x = deltaListR us M x * deltaListR us gLast x :=
    fun x => deltaListR_mul us M gLast x
  simp_rw [hmul_eq]

  have hinv_us : ∀ x v, v ∈ Ylast → deltaListR us gLast (x + v) = deltaListR us gLast x :=
    fun x v hv => deltaListR_inv us hinvLast x v hv
  have hshift_sum : ∀ v ∈ Finset.univ.filter (· ∈ Ylast),
      (∑ x : G, deltaListR us M x * deltaListR us gLast x) =
        ∑ x : G, deltaListR us gLast x * deltaListR us M (x + v) := by
    intro v hv
    have hvY : v ∈ Ylast := (Finset.mem_filter.mp hv).2
    refine (Fintype.sum_equiv (Equiv.addRight v) _ _ (fun x => ?_)).symm
    change deltaListR us gLast x * deltaListR us M (x + v) =
      deltaListR us M (x + v) * deltaListR us gLast (x + v)
    rw [hinv_us x v hvY, mul_comm]
  have havg_eq : (∑ x : G, deltaListR us M x * deltaListR us gLast x) =
      ∑ x : G, deltaListR us gLast x *
        ((1 / (subgroupCard Ylast : ℝ)) * ∑ v ∈ Finset.univ.filter (· ∈ Ylast), deltaListR us M (x + v)) := by
    have hcard_filt : ((Finset.univ.filter (· ∈ Ylast)).card : ℝ) = (subgroupCard Ylast : ℝ) := rfl
    calc (∑ x : G, deltaListR us M x * deltaListR us gLast x)
        = (1 / (subgroupCard Ylast : ℝ)) * ∑ v ∈ Finset.univ.filter (· ∈ Ylast),
            (∑ x : G, deltaListR us M x * deltaListR us gLast x) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_filt, ← mul_assoc, one_div_mul_cancel hYlast_pos.ne', one_mul]
      _ = (1 / (subgroupCard Ylast : ℝ)) * ∑ v ∈ Finset.univ.filter (· ∈ Ylast),
            (∑ x : G, deltaListR us gLast x * deltaListR us M (x + v)) := by
          congr 1; exact Finset.sum_congr rfl hshift_sum
      _ = ∑ x : G, (1 / (subgroupCard Ylast : ℝ)) *
            ∑ v ∈ Finset.univ.filter (· ∈ Ylast), deltaListR us gLast x * deltaListR us M (x + v) := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ = _ := Finset.sum_congr rfl (fun x _ => by rw [← Finset.mul_sum]; ring)
  rw [havg_eq, abs_div, abs_of_pos hGpos, div_eq_inv_mul, ← one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
  rw [abs_mul]

set_option maxHeartbeats 4000000 in
def isRoughEventK (Wstar y_min : ℕ) (D : K[X]) : Prop :=
  ∃ A : K[X], A.Monic ∧ A ∣ D ∧ A.natDegree ≤ Wstar ∧
    ∀ P ∈ irredSuppK (D /ₘ A), y_min ≤ P.natDegree

omit [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem exists_three_case_target_of_not_rough {D Drem : K[X]} {mW L Wstar : ℕ}
    (hDm : D.Monic) (hDrem_m : Drem.Monic) (hDrem_sqf : Squarefree Drem) (hDrem_dvd : Drem ∣ D)
    (hL_gt : ∀ P ∈ irredSuppK Drem, L < P.natDegree)
    (hDrem_deg : (mW + 1) / 2 ≤ Drem.natDegree)
    (hdeg_slack : 2 * D.natDegree + 6 * L < 3 * mW)
    (hLmW : L ≤ mW / 4) (hmW4 : 4 ≤ mW)
    (hWstar : D.natDegree - (mW - L) ≤ Wstar)
    (hnotRough : ¬ isRoughEventK Wstar (mW / 2 - L) D) :
    ∃ Qstar : K[X], Qstar.Monic ∧ Squarefree Qstar ∧ Qstar ∣ Drem ∧
      (mW + 1) / 2 ≤ Qstar.natDegree ∧ Qstar.natDegree ≤ mW - L ∧
      ((irredSuppK Qstar).card = 1 ∨ (irredSuppK Qstar).card = 2 ∨ Qstar.natDegree ≤ mW - mW / 4) := by
  set S := irredSuppK Drem
  have hS_mon : ∀ P ∈ S, P.Monic := fun _ hP => monic_of_mem_irredSuppK hP
  have hS_pr : ∀ P ∈ S, Prime P := fun _ hP => prime_of_mem_irredSuppK hP
  have hDrem_eq : Drem = ∏ P ∈ S, P := eq_prod_irredSuppK_of_monic_sqf hDrem_m hDrem_sqf
  have hDrem_sum : Drem.natDegree = ∑ P ∈ S, P.natDegree := by
    conv_lhs => rw [hDrem_eq]; exact Polynomial.natDegree_prod_of_monic S _ hS_mon
  have hmkQ : ∀ T : Finset K[X], T ⊆ S →
      let Q := ∏ P ∈ T, P
      Q.Monic ∧ Squarefree Q ∧ Q ∣ Drem ∧ Q.natDegree = ∑ P ∈ T, P.natDegree ∧
      irredSuppK Q = T := by
    intro T hTS Q
    have hTm : ∀ P ∈ T, P.Monic := fun P hP => hS_mon P (hTS hP)
    have hTpr : ∀ P ∈ T, Prime P := fun P hP => hS_pr P (hTS hP)
    have hQm : Q.Monic := Polynomial.monic_prod_of_monic T id hTm
    have hQeq_supp : irredSuppK Q = T := irredSuppK_prod_monic_primes T (fun P hP => ⟨hTm P hP, hTpr P hP⟩)
    have hQdvd : Q ∣ Drem := by rw [hDrem_eq]; exact Finset.prod_dvd_prod_of_subset _ _ _ hTS
    have hQsqf : Squarefree Q := hDrem_sqf.squarefree_of_dvd hQdvd
    exact ⟨hQm, hQsqf, hQdvd, Polynomial.natDegree_prod_of_monic T id hTm, hQeq_supp⟩
  have hnot_big : ∀ T : Finset K[X], T ⊆ S →
      mW - L < (∑ P ∈ T, P.natDegree) →
      (∀ P ∈ T, mW / 2 - L ≤ P.natDegree) → False := by
    intro T hTS hdegT hminT
    obtain ⟨hQm, _, hQdvd, hQdeg, hQsupp⟩ := hmkQ T hTS
    set Q := ∏ P ∈ T, P
    have hQD : Q ∣ D := dvd_trans hQdvd hDrem_dvd
    set A := D /ₘ Q
    have hQA : Q * A = D := by
      have h1 := Polynomial.modByMonic_add_div D Q
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hQm).mpr hQD, zero_add] at h1; exact h1
    have hAm : A.Monic := by
      rw [Polynomial.Monic]
      have hlc := congrArg Polynomial.leadingCoeff hQA
      rw [Polynomial.leadingCoeff_mul, hQm.leadingCoeff, one_mul, hDm.leadingCoeff] at hlc
      exact hlc
    have hAD : A ∣ D := ⟨Q, by rw [mul_comm, hQA]⟩
    have hdivA : D /ₘ A = Q := by
      have h1 := Polynomial.modByMonic_add_div D A
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hAm).mpr hAD, zero_add] at h1
      exact mul_left_cancel₀ hAm.ne_zero (by rw [h1, mul_comm, hQA])
    have hAdeg : A.natDegree ≤ Wstar := by
      have hsum : Q.natDegree + A.natDegree = D.natDegree := by
        rw [← Polynomial.natDegree_mul hQm.ne_zero hAm.ne_zero, hQA]
      omega
    exact hnotRough ⟨A, hAm, hAD, hAdeg, fun P hP => by
      rw [hdivA, hQsupp] at hP; exact hminT P hP⟩
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hDrem_sum; omega
  obtain ⟨P₁, hP1S, hP1max⟩ := Finset.exists_max_image S Polynomial.natDegree hSne
  have hP1_le : P₁.natDegree ≤ mW - L := by
    by_contra hgt; push Not at hgt
    exact hnot_big {P₁} (Finset.singleton_subset_iff.mpr hP1S)
      (by simpa using hgt) (fun P hP => by rw [Finset.mem_singleton.mp hP]; omega)
  by_cases hC2 : (mW + 1) / 2 ≤ P₁.natDegree
  · obtain ⟨hQm, hQsqf, hQdvd, hQdeg, hQsupp⟩ := hmkQ {P₁} (Finset.singleton_subset_iff.mpr hP1S)
    exact ⟨∏ P ∈ ({P₁} : Finset K[X]), P, hQm, hQsqf, hQdvd, by simpa [hQdeg] using hC2,
      by simpa [hQdeg] using hP1_le, Or.inl (by rw [hQsupp, Finset.card_singleton])⟩
  · push Not at hC2
    by_cases hC4 : ∃ P₂ ∈ S.erase P₁,
        (mW + 1) / 2 ≤ P₁.natDegree + P₂.natDegree ∧ P₁.natDegree + P₂.natDegree ≤ mW - L
    · obtain ⟨P₂, hP2e, hlo, hhi⟩ := hC4
      have hne12 : P₁ ≠ P₂ := (Finset.ne_of_mem_erase hP2e).symm
      have hsub : ({P₁, P₂} : Finset K[X]) ⊆ S := by
        intro P hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
        rcases hP with rfl | rfl
        · exact hP1S
        · exact Finset.mem_of_mem_erase hP2e
      obtain ⟨hQm, hQsqf, hQdvd, hQdeg, hQsupp⟩ := hmkQ {P₁, P₂} hsub
      rw [Finset.sum_pair hne12] at hQdeg
      exact ⟨∏ P ∈ ({P₁, P₂} : Finset K[X]), P, hQm, hQsqf, hQdvd, by omega, by omega,
        Or.inr (Or.inl (by rw [hQsupp, Finset.card_pair hne12]))⟩
    · push Not at hC4

      have hP1_small : P₁.natDegree < mW / 2 - L := by
        by_contra hbig; push Not at hbig
        have hbig_rest : ∀ P ∈ S.erase P₁, mW / 2 - L + 2 ≤ P.natDegree := by
          intro P hPe
          have hPS := Finset.mem_of_mem_erase hPe
          have hPL := hL_gt P hPS
          have hgt_hi := hC4 P hPe (by omega)
          omega
        have hEr_ne : (S.erase P₁).Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hS1 : S = {P₁} := by
            ext P; simp only [Finset.mem_singleton]
            constructor
            · intro hP; by_contra hne
              have : P ∈ S.erase P₁ := Finset.mem_erase.mpr ⟨hne, hP⟩
              rw [hemp] at this; exact Finset.notMem_empty P this
            · rintro rfl; exact hP1S
          rw [hS1, Finset.sum_singleton] at hDrem_sum; omega
        by_cases hcard2 : 2 ≤ (S.erase P₁).card
        · obtain ⟨P₂, hP2e, P₃, hP3e, h23⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.erase P₁).card)
          have h12 : P₁ ≠ P₂ := (Finset.ne_of_mem_erase hP2e).symm
          have h13 : P₁ ≠ P₃ := (Finset.ne_of_mem_erase hP3e).symm
          have hsub3 : ({P₁, P₂, P₃} : Finset K[X]) ⊆ S := by
            intro P hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
            rcases hP with rfl | rfl | rfl
            · exact hP1S
            · exact Finset.mem_of_mem_erase hP2e
            · exact Finset.mem_of_mem_erase hP3e
          have hsum3 : P₁.natDegree + P₂.natDegree + P₃.natDegree ≤ D.natDegree := by
            have hle1 : (∑ P ∈ ({P₁, P₂, P₃} : Finset K[X]), P.natDegree) ≤ ∑ P ∈ S, P.natDegree :=
              Finset.sum_le_sum_of_subset hsub3
            have hle2 : Drem.natDegree ≤ D.natDegree := Polynomial.natDegree_le_of_dvd hDrem_dvd hDm.ne_zero
            rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hle1
            omega
          have h2 := hbig_rest P₂ hP2e
          have h3 := hbig_rest P₃ hP3e
          omega
        · have hcard1 : (S.erase P₁).card = 1 := by
            have := Finset.card_pos.mpr hEr_ne; omega
          obtain ⟨P₂, hEr_eq⟩ := Finset.card_eq_one.mp hcard1
          have hP2e : P₂ ∈ S.erase P₁ := by rw [hEr_eq]; exact Finset.mem_singleton_self P₂
          have h12 : P₁ ≠ P₂ := (Finset.ne_of_mem_erase hP2e).symm
          have hS2 : S = {P₁, P₂} := by
            ext P; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hP; by_cases h1 : P = P₁
              · exact Or.inl h1
              · have hm : P ∈ S.erase P₁ := Finset.mem_erase.mpr ⟨h1, hP⟩
                rw [hEr_eq, Finset.mem_singleton] at hm; exact Or.inr hm
            · rintro (rfl | rfl)
              · exact hP1S
              · exact Finset.mem_of_mem_erase hP2e
          have h2 := hbig_rest P₂ hP2e
          have hgt_hi := hC4 P₂ hP2e (by omega)
          exact hnot_big S (Finset.Subset.refl S) (by rw [hS2, Finset.sum_pair h12]; exact hgt_hi)
            (fun P hP => by
              rw [hS2] at hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
              rcases hP with rfl | rfl <;> omega)

      have hrest_quarter : ∀ P ∈ S.erase P₁, P.natDegree ≤ mW / 4 := by
        intro P hPe
        have hle1 : P.natDegree ≤ P₁.natDegree := hP1max P (Finset.mem_of_mem_erase hPe)
        have hlt_lo : P₁.natDegree + P.natDegree < (mW + 1) / 2 := by
          by_contra hge; push Not at hge
          have hgt := hC4 P hPe hge
          omega
        omega

      have hgreedy : ∀ (R : Finset K[X]), R ⊆ S.erase P₁ →
          (mW + 1) / 2 ≤ P₁.natDegree + ∑ P ∈ R, P.natDegree →
          ∃ T ⊆ R, (mW + 1) / 2 ≤ P₁.natDegree + ∑ P ∈ T, P.natDegree ∧
            P₁.natDegree + ∑ P ∈ T, P.natDegree ≤ mW - mW / 4 := by
        intro R
        induction R using Finset.induction_on with
        | empty => intro _ hge; simp at hge; omega
        | insert a R ha ih =>
          intro hsub hge
          by_cases hR : (mW + 1) / 2 ≤ P₁.natDegree + ∑ P ∈ R, P.natDegree
          · obtain ⟨T, hTR, hlo, hhi⟩ := ih (Finset.Subset.trans (Finset.subset_insert a R) hsub) hR
            exact ⟨T, Finset.Subset.trans hTR (Finset.subset_insert a R), hlo, hhi⟩
          · push Not at hR
            have ha_le : a.natDegree ≤ mW / 4 := hrest_quarter a (hsub (Finset.mem_insert_self a R))
            refine ⟨insert a R, Finset.Subset.refl _, hge, ?_⟩
            rw [Finset.sum_insert ha]; omega
      have hEr_sum : P₁.natDegree + ∑ P ∈ S.erase P₁, P.natDegree = Drem.natDegree := by
        rw [hDrem_sum, Finset.add_sum_erase S _ hP1S]
      obtain ⟨T, hTsub, hTlo, hThi⟩ := hgreedy (S.erase P₁) (Finset.Subset.refl _) (by omega)
      have hP1nT : P₁ ∉ T := fun h => (Finset.notMem_erase P₁ S) (hTsub h)
      have hsubS : insert P₁ T ⊆ S := by
        intro P hP; rcases Finset.mem_insert.mp hP with rfl | hPT
        · exact hP1S
        · exact Finset.mem_of_mem_erase (hTsub hPT)
      obtain ⟨hQm, hQsqf, hQdvd, hQdeg, _⟩ := hmkQ (insert P₁ T) hsubS
      rw [Finset.sum_insert hP1nT] at hQdeg
      exact ⟨∏ P ∈ insert P₁ T, P, hQm, hQsqf, hQdvd, by omega, by omega, Or.inr (Or.inr (by omega))⟩

omit [Field K] [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem telescoping_prod_identity : ∀ (d : ℕ) (E : Fin d → ℝ),
    (1 : ℝ) =
      (∑ j : Fin d, (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩) * (1 - E j)) +
      ∏ j : Fin d, E j := by
  intro d
  induction d with
  | zero => intro E; simp
  | succ d ih =>
    intro E
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hih := ih (fun j : Fin d => E j.castSucc)
    have hsum_eq : (∑ j : Fin d, (∏ l : Fin j.castSucc.1, E ⟨l.1, Nat.lt_trans l.2 j.castSucc.2⟩) * (1 - E j.castSucc)) =
        ∑ j : Fin d, (∏ l : Fin j.1, E (Fin.castSucc ⟨l.1, Nat.lt_trans l.2 j.2⟩)) * (1 - E j.castSucc) := rfl
    have hlast_eq : (∏ l : Fin (Fin.last d).1, E ⟨l.1, Nat.lt_trans l.2 (Fin.last d).2⟩) =
        ∏ j : Fin d, E j.castSucc := rfl
    rw [hsum_eq, hlast_eq]
    linarith

omit [Field K] [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem multi_axis_telescoping_bound {α : Type*} (S : Finset α) (hSne : S.Nonempty)
    (d : ℕ) (M : α → ℝ) (hM : ∀ x ∈ S, |M x| ≤ 1)
    (E : Fin d → α → ℝ) (hE0 : ∀ j, ∀ x ∈ S, 0 ≤ E j x) :
    |(∑ x ∈ S, M x) / (S.card : ℝ)| ≤
      (∑ j : Fin d,
        |(∑ x ∈ S, M x * (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) / (S.card : ℝ)|) +
      (∑ x ∈ S, ∏ j : Fin d, E j x) / (S.card : ℝ) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hSne
  have hsplit : (∑ x ∈ S, M x) =
      (∑ j : Fin d, ∑ x ∈ S, M x * (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) +
      ∑ x ∈ S, M x * ∏ j : Fin d, E j x := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have ht := telescoping_prod_identity d (fun j => E j x)
    calc M x = M x * 1 := (mul_one _).symm
      _ = M x * ((∑ j : Fin d, (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) +
            ∏ j : Fin d, E j x) := by rw [← ht]
      _ = _ := by rw [mul_add, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hsplit, add_div]
  have h1 : |((∑ j : Fin d, ∑ x ∈ S, M x * (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) / (S.card : ℝ)) +
      (∑ x ∈ S, M x * ∏ j : Fin d, E j x) / (S.card : ℝ)| ≤
      |(∑ j : Fin d, ∑ x ∈ S, M x * (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) / (S.card : ℝ)| +
      |(∑ x ∈ S, M x * ∏ j : Fin d, E j x) / (S.card : ℝ)| := abs_add_le _ _
  refine h1.trans (add_le_add ?_ ?_)
  · rw [Finset.sum_div]; exact Finset.abs_sum_le_sum_abs _ _
  · rw [abs_div, abs_of_pos hSpos]
    refine div_le_div_of_nonneg_right ?_ hSpos.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x hx => ?_))
    rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg (fun j _ => hE0 j x hx))]
    exact (mul_le_mul_of_nonneg_right (hM x hx) (Finset.prod_nonneg (fun j _ => hE0 j x hx))).trans_eq (one_mul _)

omit [Field K] [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem multi_axis_poly_decay_master {α : Type*} (S : Finset α) (hSne : S.Nonempty)
    {d A m : ℕ} (hdA : d ≤ A) (hm3 : 3 ≤ m)
    (M : α → ℝ) (hM : ∀ x ∈ S, |M x| ≤ 1)
    (E : Fin d → α → ℝ) (hE0 : ∀ j, ∀ x ∈ S, 0 ≤ E j x)
    {C₁ C₂ : ℝ} (hC2 : 0 ≤ C₂)
    (hgood : ∀ j : Fin d,
      |(∑ x ∈ S, M x * (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) / (S.card : ℝ)| ≤
        C₂ / (m : ℝ) ^ A)
    (hbad : (∑ x ∈ S, ∏ j : Fin d, E j x) / (S.card : ℝ) ≤
      C₁ * (Real.log (m : ℝ) / (m : ℝ)) ^ d) :
    |(∑ x ∈ S, M x) / (S.card : ℝ)| ≤
      (C₁ + (d : ℝ) * C₂) * (Real.log (m : ℝ) / (m : ℝ)) ^ d := by
  have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
    rw [Real.le_log_iff_exp_le hm_pos]
    have hexp : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    linarith
  have hinv_le : 1 / (m : ℝ) ^ A ≤ (Real.log (m : ℝ) / (m : ℝ)) ^ d := by
    rw [div_pow, one_div]
    calc ((m : ℝ) ^ A)⁻¹
        ≤ ((m : ℝ) ^ d)⁻¹ := inv_anti₀ (pow_pos hm_pos d) (pow_le_pow_right₀ hm_ge1 hdA)
      _ = 1 / (m : ℝ) ^ d := (one_div _).symm
      _ ≤ Real.log (m : ℝ) ^ d / (m : ℝ) ^ d :=
          div_le_div_of_nonneg_right (one_le_pow₀ hlog_ge1) (pow_nonneg hm_pos.le d)
  have hsum_good : (∑ j : Fin d,
      |(∑ x ∈ S, M x * (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) / (S.card : ℝ)|) ≤
      ((d : ℝ) * C₂) * (Real.log (m : ℝ) / (m : ℝ)) ^ d := by
    calc _ ≤ ∑ _j : Fin d, (C₂ / (m : ℝ) ^ A) := Finset.sum_le_sum (fun j _ => hgood j)
      _ = (d : ℝ) * (C₂ * (1 / (m : ℝ) ^ A)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (d : ℝ) * (C₂ * (Real.log (m : ℝ) / (m : ℝ)) ^ d) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le hC2) (Nat.cast_nonneg d)
      _ = ((d : ℝ) * C₂) * (Real.log (m : ℝ) / (m : ℝ)) ^ d := by ring
  calc |(∑ x ∈ S, M x) / (S.card : ℝ)|
      ≤ (∑ j : Fin d,
          |(∑ x ∈ S, M x * (∏ l : Fin j.1, E ⟨l.1, Nat.lt_trans l.2 j.2⟩ x) * (1 - E j x)) / (S.card : ℝ)|) +
        (∑ x ∈ S, ∏ j : Fin d, E j x) / (S.card : ℝ) :=
        multi_axis_telescoping_bound S hSne d M hM E hE0
    _ ≤ ((d : ℝ) * C₂) * (Real.log (m : ℝ) / (m : ℝ)) ^ d + C₁ * (Real.log (m : ℝ) / (m : ℝ)) ^ d :=
        (add_le_add) hsum_good hbad
    _ = (C₁ + (d : ℝ) * C₂) * (Real.log (m : ℝ) / (m : ℝ)) ^ d := by ring

end SuperPolyChar2.Part32b

end Part32bGeneralAxisVdC

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoLocalFinal. See entry for licenses and changes.
section Part63S86CaseTwoLocalFinal
namespace SuperPolyChar2.Part63.S86CaseTwo

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open EulerRelative Part52LocalDensity Part52InputBins Part52ActualJointModel Part52JointBinBound
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem mem_shortPrimeBand {P : K[X]} {a z : ℕ} :
    P ∈ primeBand K a z ↔ P.Monic ∧ Irreducible P ∧ a ≤ P.natDegree ∧ P.natDegree ≤ z := by
  unfold primeBand
  rw [mem_biUnion]
  constructor
  · rintro ⟨d,hd,hP⟩
    obtain ⟨pm,pi,pd⟩ := mem_monicIrredFinsetK_iff.mp hP
    exact ⟨pm,pi,pd ▸ (mem_Icc.mp hd).1,pd ▸ (mem_Icc.mp hd).2⟩
  · rintro ⟨pm,pi,p0,p1⟩
    exact ⟨P.natDegree,mem_Icc.mpr ⟨p0,p1⟩,mem_monicIrredFinsetK_iff.mpr ⟨pm,pi,rfl⟩⟩

set_option maxHeartbeats 4000000 in
private theorem size_ge_four {P : K[X]} (h : 2 ≤ P.natDegree) : (4:ℝ) ≤ size P := by
  unfold size
  have hq : (2:ℝ) ≤ qK K := qK_cast_ge_two
  calc
    4 = (2:ℝ)^2 := by norm_num
    _ ≤ (qK K:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hq 2
    _ ≤ _ := pow_le_pow_right₀ (by linarith) h

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem collarBins_exact (D M : K[X]) (z : ℕ) :
    (range (z+1)).biUnion (collarBin D M z) =
      (primeBand K 2 z).filter (fun P => ¬ P∣D*M) := by
  ext P
  constructor
  · intro hp
    obtain ⟨j,hj,hs⟩ := mem_biUnion.mp hp
    obtain ⟨ht,dP,pr⟩ := mem_filter.mp hs
    have h0 := mem_shortPrimeBand.mp (mem_inter.mp ht).1
    exact mem_filter.mpr ⟨mem_shortPrimeBand.mpr ⟨h0.1,h0.2.1,dP,h0.2.2.2⟩,pr⟩
  · intro hp
    obtain ⟨hs,pr⟩ := mem_filter.mp hp
    have h0 := mem_shortPrimeBand.mp hs
    have ha : P ∈ primeBand K 1 z :=
      mem_shortPrimeBand.mpr ⟨h0.1,h0.2.1,by omega,h0.2.2.2⟩
    rw [← Part52InputBins.bins_partition K z] at ha
    obtain ⟨j,hj,hb⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hb,h0.2.2.1,pr⟩⟩

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem primeBand_union (zF zY : ℕ) :
    primeBand K 2 zF ∪ primeBand K 2 zY = primeBand K 2 (max zF zY) := by
  ext P
  simp only [mem_union,mem_shortPrimeBand,le_max_iff]
  tauto

set_option maxHeartbeats 4000000 in
theorem deleteLocal_le {α : Type*} [DecidableEq α] (S R : Finset α) (g : α→ℝ)
    (h : ∀ P∈ S, (1:ℝ)/2 ≤ g P) :
    (∏ P∈ S \ R,g P) ≤ 2^(S∩R).card * ∏ P∈ S,g P := by
  have hd : S∩R⊆ S := inter_subset_left
  have p0 : 0 ≤ ∏ P∈(S\R),g P :=
    prod_nonneg (fun P hp => (by linarith only [h P (mem_sdiff.mp hp).1]))
  have h0 : (1/2:ℝ)^(S∩R).card ≤ ∏ P∈ S∩R,g P := by
    rw [←prod_const]
    exact prod_le_prod₀ (fun _ _ => by norm_num) (fun P hp => h P (hd hp))
  rw [←prod_sdiff hd]
  have e : S \ (S∩R) = S\R := by
    ext P; simp only [mem_sdiff,mem_inter]; tauto
  rw [e]
  have B := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h0 p0) (show 0≤(2:ℝ)^(S∩R).card by positivity)
  have He : (2:ℝ)^(S∩R).card * ((1/2:ℝ)^(S∩R).card*(∏ P∈ S\R,g P))
      = ∏ P∈ S\R,g P := by
    rw [←mul_assoc,←mul_pow]
    norm_num
  rw [He] at B
  exact B.trans_eq (congrArg _ (mul_comm _ _))

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem shortPrunedMass {S : Finset K[X]} {D M : K[X]}
    (d0 : D ≠ 0) (m0 : M ≠ 0) (sp : ∀ P∈ S, P.Monic ∧ Irreducible P) :
    (S∩irredSuppK (D*M)).card ≤ (irredSuppK D).card+(irredSuppK M).card := by
  have sub : S∩irredSuppK (D*M) ⊆ irredSuppK D ∪ irredSuppK M := by
    intro P hp
    obtain ⟨hs,hm⟩ := mem_inter.mp hp
    have hD := ((mem_irredSuppK_iff (mul_ne_zero d0 m0)).mp hm).2.2
    apply mem_union.mpr
    exact ((sp P hs).2.prime.dvd_or_dvd hD).imp
      (fun H => (mem_irredSuppK_iff d0).mpr ⟨(sp P hs).1,(sp P hs).2,H⟩)
      (fun H => (mem_irredSuppK_iff m0).mpr ⟨(sp P hs).1,(sp P hs).2,H⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

set_option maxHeartbeats 4000000 in
theorem actual_merged_sieve {n zF zY : ℕ} {D M h : K[X]}
    (dM : D.Monic) (mM : M.Monic) (dm : IsCoprime D M)
    (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1)∣h)
    (bud : D.natDegree+M.natDegree+12*max zF zY≤ n)
    (f y : K[X]→ℝ) (f0 : ∀ P,0≤ f P) (f1 : ∀ P,f P≤1)
    (y0 : ∀ P,0≤ y P) (y1 : ∀ P,y P≤1)
    (rbud : (∑ P∈ primeBand K 2 zF ∪ primeBand K 2 zY,
      relax h (primeBand K 2 zF) (primeBand K 2 zY) f y P)≤1/4) :
    let L := primeBand K 2 zF
    let R := primeBand K 2 zY
    let a := leftBad h L f
    let b := rightBad h R y
    (∑ F ∈ compactCRTLayer n D M h,
      ∏ P ∈ (L∪R).filter (fun P => ¬P∣D*M), (1-mergedHit h a b F.val P)) ≤
        (qK K:ℝ)^(n-(D.natDegree+M.natDegree)) *
        (2:ℝ)^((irredSuppK D).card+(irredSuppK M).card) * (18*(1+rate 4 1)) *
        (∏ P∈ L, (1-1/size P))*(∏ P∈ R, (1-1/size P))*movingSingular h := by
  intro L R a b
  let S := L∪R
  let T := irredSuppK (D*M)
  let p := fun P => 1 - (a P+b P)/size P
  let q : ℝ := qK K
  have sp (P : K[X]) (hp : P∈ S) : P.Monic ∧ Irreducible P := by
    have hh : P∈ primeBand K 2 (max zF zY) := by rwa [←primeBand_union]
    exact ⟨(mem_shortPrimeBand.mp hh).1,(mem_shortPrimeBand.mp hh).2.1⟩
  have hq (P : K[X]) (hp : P∈ S) : 4 ≤ size P := by
    have hh : P∈ primeBand K 2 (max zF zY) := by rwa [←primeBand_union]
    exact size_ge_four (mem_shortPrimeBand.mp hh).2.2.1
  have hL (P : K[X]) := bad_left_unit (h:=h) L f0 f1 P
  have hR (P : K[X]) := bad_right_unit (h:=h) R y0 y1 P
  have gateR (P : K[X]) (hh : P∣h) : b P = 0 := by simp [b,rightBad,hh]
  have hp (P : K[X]) (hs : P∈ S) : (1:ℝ)/2 ≤ p P := by
    unfold p
    apply le_sub_comm.mp
    apply (div_le_iff₀ (by linarith only [hq P hs])).mpr
    linarith only [(hL P).2,(hR P).2,hq P hs]
  have m1 : (range (max zF zY+1)).biUnion (collarBin D M (max zF zY)) =
      S.filter (fun P => ¬ P∣D*M) := by
    rw [collarBins_exact,←primeBand_union]
  have m2 : S.filter (fun P => ¬ P∣D*M) = S\T := by
    ext P
    simp only [mem_filter,mem_sdiff]
    constructor
    · rintro ⟨hs,ht⟩
      exact ⟨hs,fun pt => ht ((mem_irredSuppK_iff (mul_ne_zero dM.ne_zero mM.ne_zero)).mp pt).2.2⟩
    · rintro ⟨hs,ht⟩
      exact ⟨hs,fun pt => ht ((mem_irredSuppK_iff (mul_ne_zero dM.ne_zero mM.ne_zero)).mpr
        ⟨(sp P hs).1,(sp P hs).2,pt⟩)⟩
  have pp (P : K[X]) : 1-(a P+b P)*localProb P = p P := by
    unfold p localProb size
    rw [div_eq_mul_inv,inv_pow]
  have H := merged_dyadic_upper dM mM dm bud a b
    (fun P => (hL P).1) (fun P => (hR P).1) (fun P => (hL P).2) (fun P => (hR P).2) gateR
  dsimp only at H
  rw [m1,prod_congr rfl (fun P _ => pp P)] at H
  refine H.trans ?_
  have hc := shortPrunedMass dM.ne_zero mM.ne_zero sp
  have m0 : 0 ≤ ∏ P∈ S,p P := prod_nonneg (fun P hs => (by linarith only [hp P hs]))
  have d := deleteLocal_le S T p hp
  have Dmain := d.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hc) m0)
  have Pmain := asymmetric_density h0 hadm sp hq f0 y0 rbud
  have F0 : 0 ≤ 1+rate 4 1 := by unfold rate; positivity
  rw [m2]
  calc
    _ ≤ q^(n-(D.natDegree+M.natDegree)) *
        ((2:ℝ)^((irredSuppK D).card+(irredSuppK M).card) * ∏ P∈ S,p P) * (1+rate 4 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Dmain (by positivity)) F0
    _ ≤ q^(n-(D.natDegree+M.natDegree)) *
        ((2:ℝ)^((irredSuppK D).card+(irredSuppK M).card) *
          (18*(∏ P∈ L,(1-1/size P))*(∏ P∈ R,(1-1/size P))*movingSingular h)) *
        (1+rate 4 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left Pmain (by positivity)) (by positivity)) F0
    _ = _ := by ring

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoLocalFinal

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoActualPack. See entry for licenses and changes.
section Part63S86CaseTwoActualPack
namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b1A
open Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
def divFactor (u : K[X]→ℝ) (F P : K[X]) : ℝ := if P∣F then u P else 1

set_option maxHeartbeats 4000000 in
theorem pack_coprime {F h D M : K[X]} (fg : IsCoprime h F) (Df : D∣F) (My : M∣F+h) :
    IsCoprime D M := by
  apply (gcd_isUnit_iff D M).mp
  have f := (gcd_dvd_left D M).trans Df
  have y := (gcd_dvd_right D M).trans My
  exact fg.isUnit_of_dvd' ((dvd_add_right f).mp y) f

set_option maxHeartbeats 4000000 in
theorem low_product_actual {F : K[X]} (f0 : F ≠ 0) (u : K[X]→ℝ) {S : Finset K[X]}
    (hp : ∀ P∈ S, P.Monic ∧ Irreducible P) :
    (∏ P∈ S∩irredSuppK F,u P) = ∏ P∈ S,divFactor u F P := by
  have e : S∩irredSuppK F = S.filter (·∣F) := by
    ext P
    rw [mem_inter,mem_filter]
    constructor
    · rintro ⟨hs,ht⟩
      exact ⟨hs,((mem_irredSuppK_iff f0).mp ht).2.2⟩
    · rintro ⟨hs,ht⟩
      exact ⟨hs,(mem_irredSuppK_iff f0).mpr ⟨(hp P hs).1,(hp P hs).2,ht⟩⟩
  rw [e,prod_filter]
  rfl

set_option maxHeartbeats 4000000 in
theorem actual_low_factor_le {F h D M : K[X]} (fg : IsCoprime h F)
    {L R : Finset K[X]} (sp : ∀ P∈ L∪R, Prime P)
    (f y : K[X]→ℝ) (f0 : ∀ P, 0≤ f P) (f1 : ∀ P, f P≤1)
    (y0 : ∀ P, 0≤ y P) (y1 : ∀ P, y P≤1) :
    (∏ P∈ L,divFactor f F P)*(∏ P∈ R,divFactor y (F+h) P) ≤
      ∏ P∈(L∪R).filter (fun P => ¬P∣D*M),
        (1-mergedHit h (leftBad h L f) (rightBad h R y) F P) := by
  let S := L∪R
  let G := S.filter (fun P => ¬P∣D*M)
  let Bf (P : K[X]) := if P∈ L then divFactor f F P else 1
  let By (P : K[X]) := if P∈ R then divFactor y (F+h) P else 1
  let g (P : K[X]) := Bf P * By P
  have hf : ∏ P∈ S,Bf P = ∏ P∈ L,divFactor f F P := by
    unfold Bf
    rw [prod_ite,filter_mem_eq_inter,inter_eq_right.mpr (subset_union_left : L⊆ S)]
    simp
  have hy : ∏ P∈ S,By P = ∏ P∈ R,divFactor y (F+h) P := by
    unfold By
    rw [prod_ite,filter_mem_eq_inter,inter_eq_right.mpr (subset_union_right : R⊆ S)]
    simp
  have gg (P : K[X]) (hp : P∈ S) :
      g P = 1-mergedHit h (leftBad h L f) (rightBad h R y) F P := by
    by_cases hh : P∣h
    · have hn : ¬P∣F := fun H => (sp P hp).not_isUnit (fg.isUnit_of_dvd' hh H)
      have hN : ¬P∣F+h := fun H => hn ((dvd_add_left hh).mp H)
      simp [g,Bf,By,divFactor,mergedHit,hn,hN]
    · by_cases hf : P∣F
      · have hN : ¬P∣F+h := fun H => hh ((dvd_add_right hf).mp H)
        by_cases hL : P∈ L <;> simp [g,Bf,By,divFactor,mergedHit,leftBad,hL,hh,hf,hN]
      · by_cases hY : P∣F+h
        · by_cases hR : P∈ R <;> simp [g,Bf,By,divFactor,mergedHit,rightBad,hY,hh,hf,hR]
        · simp [g,Bf,By,divFactor,mergedHit,hf,hY]
  have f01 (P : K[X]) : 0≤ Bf P ∧ Bf P≤1 := by
    unfold Bf divFactor
    split_ifs <;> simp [f0 P,f1 P]
  have y01 (P : K[X]) : 0≤ By P ∧ By P≤1 := by
    unfold By divFactor
    split_ifs <;> simp [y0 P,y1 P]
  rw [←hf,←hy,←prod_mul_distrib]
  change (∏ P∈ S,g P) ≤ _
  have sub : G⊆ S := filter_subset _ _
  rw [←prod_sdiff sub]
  refine (mul_le_of_le_one_left (prod_nonneg (fun P _ => mul_nonneg (f01 P).1 (y01 P).1))
    (prod_le_one₀ (fun P _ => mul_nonneg (f01 P).1 (y01 P).1)
      (fun P _ => (mul_le_mul (f01 P).2 (y01 P).2 (y01 P).1 (by norm_num)).trans_eq (by norm_num)))).trans_eq ?_
  exact prod_congr rfl fun P hp => gg P (sub hp)

variable [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem actual_pack_factor {F : K[X]} (fm : F.Monic) (z : ℕ)
    (u : K[X]→ℝ) {B : ℝ} (hB : 1≤ B) (u0 : ∀ P, 0≤ u P) (uB : ∀ P, u P≤ B) :
    ∃ T ⊆ primeBand K (z+1) F.natDegree,
      (∏ P∈ T,P) ∣ F ∧ (∏ P∈ T,P).natDegree ≤ F.natDegree/100 ∧
      (∏ P∈ irredSuppK F,u P) ≤
        B^(qK K+99)*(B^202)^T.card * ∏ P∈ primeBand K 2 z,divFactor u F P := by
  let S := irredSuppK F
  let LL := S.filter (fun P => P.natDegree<2)
  let U := S.filter (fun P => ¬ P.natDegree<2)
  let L := U.filter (fun P => P.natDegree≤ z)
  let R := U.filter (fun P => ¬P.natDegree≤ z)
  have UP : U ⊆ S := filter_subset _ _
  have RP : R ⊆ S := (filter_subset _ _).trans UP
  obtain ⟨D,dm,ds,df,dd,rr,hu⟩ :=
    large_factor_pack fm RP hB u (fun P _ => u0 P) (fun P _ => uB P)
  let T := irredSuppK D
  have hT : T⊆ primeBand K (z+1) F.natDegree := by
    intro P hp
    have hP := rr hp
    have hp' := RP hP
    have dP : z+1≤ P.natDegree := by
      have hle := (mem_filter.mp hP).2
      omega
    have dp : P.natDegree≤ F.natDegree :=
      natDegree_le_of_dvd ((mem_irredSuppK_iff fm.ne_zero).mp hp').2.2 fm.ne_zero
    exact mem_biUnion.mpr ⟨P.natDegree,mem_Icc.mpr ⟨dP,dp⟩,
      mem_monicIrredFinsetK_iff.mpr ⟨monic_of_mem_irredSuppK hp',
        irreducible_of_mem_irredSuppK hp',rfl⟩⟩
  have Td : (∏ P∈ T,P)=D := (eq_prod_irredSuppK_of_monic_sqf dm ds).symm
  have lcard : LL.card≤ qK K := by
    have sub : LL⊆ monicIrredFinsetK K 1 := by
      intro P hp
      have hP := (mem_filter.mp hp).1
      have irr := irreducible_of_mem_irredSuppK hP
      have hd := (mem_filter.mp hp).2
      have hpos := irr.natDegree_pos
      exact mem_monicIrredFinsetK_iff.mpr ⟨monic_of_mem_irredSuppK hP,irr,by omega⟩
    exact (card_le_card sub).trans (by simpa [Iq] using Iq_upper_bound (K:=K) (by decide : 0<1))
  have hL : L = primeBand K 2 z ∩ S := by
    ext P
    simp only [L,U,mem_filter,mem_inter,primeBand,mem_biUnion]
    constructor
    · rintro ⟨⟨hp,h2⟩,hz⟩
      exact ⟨⟨P.natDegree,mem_Icc.mpr ⟨by omega,hz⟩,mem_monicIrredFinsetK_iff.mpr
        ⟨monic_of_mem_irredSuppK hp,irreducible_of_mem_irredSuppK hp,rfl⟩⟩,hp⟩
    · rintro ⟨⟨d,hd,hP⟩,hp⟩
      have de := (mem_monicIrredFinsetK_iff.mp hP).2.2
      have h := mem_Icc.mp hd
      exact ⟨⟨hp,by omega⟩,by omega⟩
  have low : (∏ P∈ L,u P)=∏ P∈ primeBand K 2 z,divFactor u F P := by
    rw [hL]
    apply low_product_actual fm.ne_zero u
    intro P hp
    obtain ⟨d,_,hP⟩ := mem_biUnion.mp hp
    exact ⟨(mem_monicIrredFinsetK_iff.mp hP).1,(mem_monicIrredFinsetK_iff.mp hP).2.1⟩
  refine ⟨T,hT,by rwa [Td],by rwa [Td],?_⟩
  have hp : (∏ P∈ S,u P)=(∏ P∈ LL,u P)*(∏ P∈ L,u P)*(∏ P∈ R,u P) := by
    rw [mul_assoc,show (∏ P∈ L,u P)*(∏ P∈ R,u P)=∏ P∈ U,u P from
      prod_filter_mul_prod_filter_not _ _ _,prod_filter_mul_prod_filter_not _ _ _]
  rw [hp]
  have hh : (∏ P∈ LL,u P)≤ B^qK K := by
    calc
      _ ≤ ∏ _P∈ LL,B := prod_le_prod₀ (fun P _ => u0 P) (fun P _ => uB P)
      _ = B^LL.card := by simp
      _ ≤ _ := pow_le_pow_right₀ hB lcard
  have nL : 0≤∏ P∈ L,u P := prod_nonneg (fun P _ => u0 P)
  have nR : 0≤∏ P∈ R,u P := prod_nonneg (fun P _ => u0 P)
  apply (mul_le_mul (mul_le_mul hh le_rfl nL (by positivity)) hu nR (by positivity)).trans_eq
  rw [low,pow_add]
  ring

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoActualPack

