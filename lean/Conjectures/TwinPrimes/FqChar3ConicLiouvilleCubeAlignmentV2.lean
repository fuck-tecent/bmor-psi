import Mathlib

-- Mathematical reference: nap (Changlong Du), fq-char3-two-point-chowla,
-- commit 8d2c9e4, paper/main.tex, Proposition 10.1. Independent formal proof.

namespace CubeProof
noncomputable section
open Polynomial UniqueFactorizationMonoid
open Finset hiding normalize_gcd normalize_lcm
variable {K : Type} [Field K]

def mono (d : ℕ) (c : Fin d → K) : Polynomial K :=
  X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ)

theorem mono_monic (d : ℕ) (c : Fin d → K) : (mono d c).Monic :=
  monic_X_pow_add (degree_sum_fin_lt c)

theorem mono_deg (d : ℕ) (c : Fin d → K) : (mono d c).natDegree = d := by
  unfold mono
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt c

theorem mono_inj (d : ℕ) : Function.Injective (mono (K := K) d) := by
  have h (a : Fin d → K) (i : Fin d) : (mono d a).coeff (i:ℕ) = a i := by
    simp only [mono, coeff_add, coeff_X_pow, ne_of_lt i.isLt, ↓reduceIte, zero_add,
      finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj]
    simp
  intro a b he
  funext i
  rw [← h a i, he, h]

theorem mono_spec {p : Polynomial K} (hp : p.Monic) :
    mono p.natDegree (fun i => p.coeff (i:ℕ)) = p := by
  unfold mono
  rw [Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i) _]
  exact hp.as_sum.symm

variable [Fintype K] [DecidableEq K]

def box (L : ℕ) : Finset (Polynomial K) :=
  (range (L + 1)).biUnion (fun d => univ.image (mono (K := K) d))

theorem mem_box {L : ℕ} {p : Polynomial K} :
    p ∈ box L ↔ p.Monic ∧ p.natDegree ≤ L := by
  rw [box, mem_biUnion]
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨c, _, rfl⟩ := mem_image.mp h
    exact ⟨mono_monic d c, by rw [mono_deg]; exact Nat.le_of_lt_succ (mem_range.mp hd)⟩
  · rintro ⟨hp, hd⟩
    exact ⟨_,mem_range.mpr (Nat.lt_succ_of_le hd),mem_image.mpr ⟨_,mem_univ _,mono_spec hp⟩⟩

theorem box_sum {M : Type} [AddCommMonoid M] (L : ℕ) (f : Polynomial K → M) :
    (∑ A ∈ box L, f A) = ∑ d ∈ range (L+1), ∑ c : Fin d → K, f (mono d c) := by
  rw [box, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun d _ =>
      Finset.sum_image (fun _ _ _ _ he => mono_inj d he)
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p h₁ h₂
    obtain ⟨a,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨b,_,hb⟩ := mem_image.mp h₂
    exact hij (by simpa only [mono_deg] using congrArg natDegree hb.symm)

omit [Fintype K] in
theorem gcd_monic {p : Polynomial K} (hp : p ≠ 0) (q : Polynomial K) :
    (GCDMonoid.gcd p q).Monic := by
  have hg := monic_normalize (ne_zero_of_dvd_ne_zero hp (GCDMonoid.gcd_dvd_left p q))
  rw [normalize_gcd] at hg
  exact hg

omit [Fintype K] [DecidableEq K] in
theorem monic_div {p q : Polynomial K} (hp : p.Monic) (hq : q.Monic) (hd : q ∣ p) :
    (p / q).Monic := by
  apply hq.of_mul_monic_left
  rw [EuclideanDomain.mul_div_cancel' hq.ne_zero hd]
  exact hp


private def lcmPair (x : Polynomial K × Polynomial K) :
    Polynomial K × Polynomial K × Polynomial K :=
  let g := GCDMonoid.gcd x.1 x.2
  (g, x.1 / g, x.2 / g)

omit [Fintype K] in
private theorem lcmPair_left {x : Polynomial K × Polynomial K}
    (ha : x.1.Monic) :
    ((lcmPair x).1 * (lcmPair x).2.1, (lcmPair x).1 * (lcmPair x).2.2) = x := by
  have hg := (gcd_monic ha.ne_zero x.2).ne_zero
  simp only [lcmPair, EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _),
    EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)]

private theorem lcmPair_mem {L : ℕ} {x : Polynomial K × Polynomial K}
    (hx : x ∈ box L ×ˢ box L) :
    lcmPair x ∈ box L ×ˢ (box L ×ˢ box L) := by
  obtain ⟨hx,hy⟩ := mem_product.mp hx
  obtain ⟨ha,ha'⟩ := mem_box.mp hx
  obtain ⟨hb,hb'⟩ := mem_box.mp hy
  have hg := gcd_monic ha.ne_zero x.2
  have hga := gcd_dvd_left x.1 x.2
  have hgb := gcd_dvd_right x.1 x.2
  have hqa := monic_div ha hg hga
  have hqb := monic_div hb hg hgb
  have hda : x.1 / GCDMonoid.gcd x.1 x.2 ∣ x.1 :=
    ⟨GCDMonoid.gcd x.1 x.2, by rw [mul_comm, EuclideanDomain.mul_div_cancel' hg.ne_zero hga]⟩
  have hdb : x.2 / GCDMonoid.gcd x.1 x.2 ∣ x.2 :=
    ⟨GCDMonoid.gcd x.1 x.2, by rw [mul_comm, EuclideanDomain.mul_div_cancel' hg.ne_zero hgb]⟩
  exact mem_product.mpr ⟨mem_box.mpr ⟨hg, (natDegree_le_of_dvd hga ha.ne_zero).trans ha'⟩,
    mem_product.mpr ⟨mem_box.mpr ⟨hqa, (natDegree_le_of_dvd hda ha.ne_zero).trans ha'⟩,
      mem_box.mpr ⟨hqb, (natDegree_le_of_dvd hdb hb.ne_zero).trans hb'⟩⟩⟩


private def lcw (x : Polynomial K) : ℝ :=
  (Fintype.card K : ℝ) ^ (-(2 * x.natDegree : ℤ))

private def lcw3 (x : Polynomial K × Polynomial K × Polynomial K) : ℝ :=
  lcw x.1 * (lcw x.2.1 * lcw x.2.2)

private theorem lcw_pair (x : Polynomial K × Polynomial K)
    (ha : x.1.Monic) (hb : x.2.Monic) :
    lcw (GCDMonoid.lcm x.1 x.2) = lcw3 (lcmPair x) := by
  let g := GCDMonoid.gcd x.1 x.2
  have hg : g.Monic := gcd_monic ha.ne_zero x.2
  have hga : g ∣ x.1 := gcd_dvd_left _ _
  have hgb : g ∣ x.2 := gcd_dvd_right _ _
  have hqa := monic_div ha hg hga
  have hqb := monic_div hb hg hgb
  have hda := natDegree_mul hg.ne_zero hqa.ne_zero
  have hdb := natDegree_mul hg.ne_zero hqb.ne_zero
  rw [EuclideanDomain.mul_div_cancel' hg.ne_zero hga] at hda
  rw [EuclideanDomain.mul_div_cancel' hg.ne_zero hgb] at hdb
  have hn := mul_ne_zero ha.ne_zero hb.ne_zero
  have has : Associated (g * GCDMonoid.lcm x.1 x.2) (x.1 * x.2) := gcd_mul_lcm _ _
  have hnl := has.ne_zero_iff.mpr hn
  have he := le_antisymm (natDegree_le_of_dvd has.dvd hn)
    (natDegree_le_of_dvd has.symm.dvd hnl)
  rw [natDegree_mul hg.ne_zero (right_ne_zero_of_mul hnl),
    natDegree_mul ha.ne_zero hb.ne_zero] at he
  have hdeg : (GCDMonoid.lcm x.1 x.2).natDegree =
      g.natDegree + ((x.1 / g).natDegree + (x.2 / g).natDegree) := by omega
  have hq : (Fintype.card K : ℝ) ≠ 0 := by positivity
  unfold lcw3
  change lcw _ = lcw g * (lcw (x.1 / g) * lcw (x.2 / g))
  unfold lcw
  rw [hdeg, ← zpow_add₀ hq, ← zpow_add₀ hq]
  congr 1
  push_cast
  ring

private theorem lcw_sum (L : ℕ) :
    (∑ p ∈ box (K := K) L, lcw p) ≤ (1 - (Fintype.card K : ℝ)⁻¹)⁻¹ := by
  have hq : 1 < (Fintype.card K : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := K))
  have hqp : 0 < (Fintype.card K : ℝ) := by linarith
  have hi : (Fintype.card K : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  rw [box_sum]
  calc
    _ = ∑ d ∈ range (L+1), ((Fintype.card K : ℝ)⁻¹) ^ d := by
      refine sum_congr rfl fun d _ => ?_
      simp only [lcw, mono_deg, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      rw [show (2 * (d : ℤ)) = ((d + d : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        pow_add, inv_pow]
      field_simp
    _ ≤ _ := by
      rw [← one_div (1 - (Fintype.card K : ℝ)⁻¹), le_div_iff₀ (sub_pos.mpr hi), geom_sum_mul_neg]
      exact sub_le_self _ (by positivity)


theorem lcm_bound (L : ℕ) :
    (∑ d₁ ∈ Finset.range (L + 1), ∑ d₂ ∈ Finset.range (L + 1),
      ∑ c₁ : Fin d₁ → K, ∑ c₂ : Fin d₂ → K,
        (Fintype.card K : ℝ) ^ (-(2 * (GCDMonoid.lcm (mono d₁ c₁) (mono d₂ c₂)).natDegree : ℤ)))
      ≤ (1 - (Fintype.card K : ℝ)⁻¹) ^ (-3 : ℤ) := by
  let S := box (K := K) L
  have hinj : Set.InjOn lcmPair (↑(S ×ˢ S) : Set (Polynomial K × Polynomial K)) := by
    intro x hx y hy he
    have ha := (mem_box.mp (mem_product.mp hx).1).1
    have hb := (mem_box.mp (mem_product.mp hy).1).1
    have ex := lcmPair_left (x := x) ha
    rw [he, lcmPair_left (x := y) hb] at ex
    exact ex.symm
  have hsub : (S ×ˢ S).image lcmPair ⊆ S ×ˢ (S ×ˢ S) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact lcmPair_mem hx
  have hnn (p : Polynomial K) : 0 ≤ lcw p := by
    unfold lcw
    positivity
  calc
    _ = ∑ x ∈ S ×ˢ S, lcw (GCDMonoid.lcm x.1 x.2) := by
      unfold S
      rw [sum_product]
      simp_rw [box_sum]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]
      rfl
    _ = ∑ x ∈ (S ×ˢ S).image lcmPair, lcw3 x := by
      rw [sum_image hinj]
      exact sum_congr rfl fun x hx =>
        lcw_pair x (mem_box.mp (mem_product.mp hx).1).1 (mem_box.mp (mem_product.mp hx).2).1
    _ ≤ ∑ x ∈ S ×ˢ (S ×ˢ S), lcw3 x := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      exact fun x _ _ => mul_nonneg (hnn _) (mul_nonneg (hnn _) (hnn _))
    _ = (∑ p ∈ S, lcw p) ^ 3 := by
      simp only [sum_product, lcw3, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    _ ≤ ((1 - (Fintype.card K : ℝ)⁻¹)⁻¹)^3 :=
      pow_le_pow_left₀ (sum_nonneg fun x _ => hnn x) (lcw_sum L) 3
    _ = _ := by rw [zpow_neg, zpow_ofNat, inv_pow]


end
end CubeProof

namespace CubeProof
noncomputable section
open Polynomial UniqueFactorizationMonoid
open Finset hiding normalize_gcd normalize_lcm
variable {K : Type} [Field K]
theorem sq_extract {F : Polynomial K} (hF : F ≠ 0) [DecidableEq K] :
    ∃ d : Polynomial K, d.Monic ∧ d ^ 2 ∣ F ∧ Squarefree (F / d ^ 2) := by
  obtain ⟨e,t,het,ht⟩ := exists_sq_mul_squarefree F
  have he : e ≠ 0 := by
    intro h
    apply hF
    rw [← het,h]
    simp
  let d := normalize e
  have hd : d.Monic := monic_normalize he
  obtain ⟨u,hu⟩ := normalize_associated e
  have hh : d ^ 2 * (t * (u : Polynomial K)^2) = F := by
    rw [← het,← hu]
    unfold d
    ring
  have hdiv : d ^ 2 ∣ F := ⟨_, hh.symm⟩
  have hne : d ^ 2 ≠ 0 := pow_ne_zero _ hd.ne_zero
  have heq : F / d ^ 2 = t * (u : Polynomial K)^2 :=
    mul_left_cancel₀ hne ((EuclideanDomain.mul_div_cancel' hne hdiv).trans hh.symm)
  refine ⟨d,hd,hdiv,?_⟩
  rw [heq]
  exact fun z hz => ht z ((u.isUnit.pow 2).dvd_mul_right.mp hz)

theorem sq_forces_dvd {a b t : Polynomial K} (hb : b ≠ 0) (ht : Squarefree t)
    (ha : a ^ 2 ∣ b ^ 2 * t) : a ∣ b := by
  classical
  let g := GCDMonoid.gcd a b
  have hg : g ≠ 0 := ne_zero_of_dvd_ne_zero hb (GCDMonoid.gcd_dvd_right a b)
  have he₁ : g * (a / g) = a :=
    EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_left a b)
  have he₂ : g * (b / g) = b :=
    EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_right a b)
  have hc : IsCoprime ((a / g) ^ 2) ((b / g) ^ 2) :=
    (isCoprime_div_gcd_div_gcd (p := a) hb).pow
  have hu : IsUnit (a / g) := by
    apply ht
    rw [← sq]
    apply hc.dvd_of_dvd_mul_left
    apply (mul_dvd_mul_iff_left (pow_ne_zero 2 hg)).mp
    rw [← mul_pow, he₁, ← mul_assoc, ← mul_pow, he₂]
    exact ha
  exact (dvd_of_eq he₁.symm).trans ((mul_dvd_mul_left g (hu.dvd (a := b/g))).trans
    (dvd_of_eq he₂))

theorem sign_sq [DecidableEq K] {d t : Polynomial K} (hd : d ≠ 0) (ht : t ≠ 0) :
    (-1:ℤ) ^ (normalizedFactors (d ^ 2 * t)).card =
    (-1:ℤ) ^ (normalizedFactors t).card := by
  rw [normalizedFactors_mul (pow_ne_zero _ hd) ht, sq, normalizedFactors_mul hd hd,
    Multiset.card_add, Multiset.card_add, pow_add, ← two_mul, pow_mul]
  norm_num

theorem peel [Fintype K] [DecidableEq K] (mu lam : Polynomial K → ℤ)
    (hmu : ∀ f : Polynomial K, f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0) ∧
        (lam f = (-1 : ℤ) ^ (normalizedFactors f).card))
    (F : Polynomial K) (hF : F ≠ 0) :
    lam F = ∑ d ∈ Finset.range (F.natDegree / 2 + 1), ∑ c : Fin d → K,
      @ite ℤ ((mono d c) ^ 2 ∣ F) (Classical.propDecidable _) (mu (F / (mono d c) ^ 2)) 0 := by
  classical
  obtain ⟨a,hm,ha,hs⟩ := sq_extract hF
  have he : a ^ 2 * (F / a ^ 2) = F := EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hm.ne_zero) ha
  have hn : F / a ^ 2 ≠ 0 := ne_zero_of_dvd_ne_zero hF ⟨a ^ 2, by rw [mul_comm, he]⟩
  have hab : a ∈ box (F.natDegree / 2) := by
    have hl := natDegree_le_of_dvd ha hF
    rw [natDegree_pow] at hl
    exact mem_box.mpr ⟨hm, by omega⟩
  let f : Polynomial K → ℤ := fun d => if d ^ 2 ∣ F then mu (F / d ^ 2) else 0
  change lam F = ∑ d ∈ range (F.natDegree/2 + 1), ∑ c : Fin d → K, f (mono d c)
  rw [← box_sum, Finset.sum_eq_single_of_mem a hab]
  · unfold f
    rw [ite_eq_left ha, (hmu _ hF).2.2, (hmu _ hn).1 hs]
    exact (congrArg (fun p : Polynomial K => (-1:ℤ) ^ (normalizedFactors p).card)
      he.symm).trans (sign_sq hm.ne_zero hn)
  · intro b hb hne
    have hb' := (mem_box.mp hb).1
    unfold f
    split
    · rename_i h
      have he' : b ^ 2 * (F / b ^ 2) = F :=
        EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hb'.ne_zero) h
      have hn' : F / b ^ 2 ≠ 0 := ne_zero_of_dvd_ne_zero hF ⟨b ^ 2, by rw [mul_comm, he']⟩
      apply (hmu _ hn').2.1
      intro hs'
      have hba : b ∣ a := sq_forces_dvd hm.ne_zero hs (by rw [he]; exact h)
      have hab' : a ∣ b := sq_forces_dvd hb'.ne_zero hs' (by rw [he']; exact ha)
      exact hne (eq_of_monic_of_associated hb' hm (associated_of_dvd_dvd hba hab'))
    · rfl

end
end CubeProof

namespace CubeProof
noncomputable section
open Polynomial UniqueFactorizationMonoid
open Finset hiding normalize_gcd normalize_lcm
variable {K : Type} [Field K]
theorem cube_deriv [CharP K 3] (A B : Polynomial K) :
    derivative (A ^ 3 * B) = A ^ 3 * derivative B := by
  have h : derivative (A ^ 3) = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero K 3, map_zero, zero_mul, zero_mul]
  rw [derivative_mul, h, zero_mul, zero_add]

theorem cube_shift [CharP K 3] (A B : Polynomial K) :
    derivative (A + B ^ 3) = derivative A := by
  rw [map_add, derivative_pow, CharP.cast_eq_zero K 3, map_zero, zero_mul, zero_mul, add_zero]

theorem align [CharP K 3] (a b h π G u v x : Polynomial K) (hv : b ^ 2 * v = a ^ 2 * u + h) :
    let s := a * b
    let F₀ := b ^ 2 * G + u
    let F₁ := a ^ 2 * G + v
    let U := derivative (π * G)
    let C₀ := derivative (b * π * F₀)
    let C₁ := derivative (a * π * F₁)
    let R₀ := a ^ 3 * C₀
    let R₁ := b ^ 3 * C₁
    (R₀ = s ^ 3 * U + derivative (a ^ 3 * b * π * u)) ∧
    (R₁ = s ^ 3 * U + derivative (b ^ 3 * a * π * v)) ∧
    (R₁ - R₀ = derivative (π * s * h)) ∧
    (∀ (Qstar π₀ Δπ : Polynomial K),
      π - π₀ = (s * Qstar) ^ 3 * Δπ →
      derivative (a ^ 3 * b * π * u) - derivative (a ^ 3 * b * π₀ * u) =
        (s * Qstar) ^ 3 * derivative (a ^ 3 * b * Δπ * u)) ∧
    (let G' := G + π ^ 2 * x ^ 3
     let F₀' := b ^ 2 * G' + u
     let F₁' := a ^ 2 * G' + v
     F₀' = F₀ + b ^ 2 * π ^ 2 * x ^ 3 ∧
     F₁' = F₁ + a ^ 2 * π ^ 2 * x ^ 3 ∧
     derivative (π * G') = U ∧
     derivative (b * π * F₀') = C₀ ∧
     derivative (a * π * F₁') = C₁) := by
  intro s F₀ F₁ U C₀ C₁ R₀ R₁
  have h₀ : R₀ = s ^ 3 * U + derivative (a ^ 3 * b * π * u) := by
    unfold R₀ C₀ U F₀ s
    rw [← cube_deriv, ← cube_deriv, ← map_add]
    congr 1
    ring
  have h₁ : R₁ = s ^ 3 * U + derivative (b ^ 3 * a * π * v) := by
    unfold R₁ C₁ U F₁ s
    rw [← cube_deriv, ← cube_deriv, ← map_add]
    congr 1
    ring
  refine ⟨h₀,h₁,?_,?_,?_⟩
  · rw [h₁,h₀,add_sub_add_left_eq_sub,← map_sub]
    congr 1
    unfold s
    linear_combination a * b * π * hv
  · intro Q π₀ Δπ he
    rw [← map_sub,← cube_deriv]
    congr 1
    linear_combination a ^ 3 * b * u * he
  · intro G' F₀' F₁'
    have ha : F₀' = F₀ + b ^ 2 * π ^ 2 * x ^ 3 := by unfold F₀' F₀ G'; ring
    have hb : F₁' = F₁ + a ^ 2 * π ^ 2 * x ^ 3 := by unfold F₁' F₁ G'; ring
    refine ⟨ha,hb,?_,?_,?_⟩
    · rw [show π * G' = π * G + (π * x) ^ 3 by unfold G'; ring, cube_shift]
    · rw [ha,show b * π * (F₀ + b ^ 2 * π ^ 2 * x ^ 3) =
        b * π * F₀ + (b * π * x) ^ 3 by ring, cube_shift]
    · rw [hb,show a * π * (F₁ + a ^ 2 * π ^ 2 * x ^ 3) =
        a * π * F₁ + (a * π * x) ^ 3 by ring, cube_shift]

end
end CubeProof

namespace CubeProof
noncomputable section
open Polynomial UniqueFactorizationMonoid
open Finset hiding normalize_gcd normalize_lcm
variable {K : Type} [Field K]
theorem shift_res {p : Polynomial K} (hp : p.Monic) (f : Polynomial K) (n : ℕ)
    (hn : f.natDegree ≤ n) : p.resultant f p.natDegree n = p.resultant f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [resultant_add_right_deg p f _ _ k le_rfl, hp.coeff_natDegree, one_pow, one_mul]

theorem res_add {p : Polynomial K} (hp : p.Monic) (f g : Polynomial K) :
    p.resultant (f + p * g) = p.resultant f := by
  let n := max (f + p * g).natDegree (max f.natDegree (g.natDegree + p.natDegree))
  rw [← shift_res hp _ n (le_max_left _ _), ← shift_res hp f n
    (le_trans (le_max_left _ _) (le_max_right _ _))]
  exact resultant_add_mul_right _ _ _ _ _ (le_trans (le_max_right _ _) (le_max_right _ _)) le_rfl

theorem res_mul {p : Polynomial K} (hp : p.Monic) (f g : Polynomial K) :
    p.resultant (f * g) = p.resultant f * p.resultant g := by
  rw [← shift_res hp _ _ (natDegree_mul_le (p := f) (q := g))]
  exact resultant_mul_right _ _ _ _ le_rfl

theorem res_derivative {p : Polynomial K} (hp : p.Monic) (f : Polynomial K) :
    p.resultant (derivative (f * p)) =
      p.resultant f * p.resultant (derivative p) := by
  rw [derivative_mul, add_comm, mul_comm (derivative f), res_add hp, res_mul hp]

variable [Fintype K] [DecidableEq K]

open Classical in
def irrDeg (d : ℕ) : Finset (Polynomial K) :=
  (@Finset.filter (Fin d → K) (fun c => Irreducible (mono d c))
    (Classical.decPred _) Finset.univ).image (mono d)

open Classical in
def pd (Q : Polynomial K) : Finset (Polynomial K) :=
  Finset.biUnion (Finset.range (Q.natDegree + 1)) (fun d =>
    @Finset.filter (Polynomial K) (fun p => p ∣ Q) (Classical.decPred _) (irrDeg d))

theorem in_pd {Q p : Polynomial K} (hQ : Q ≠ 0) (hp : p.Monic) (hi : Irreducible p)
    (hd : p ∣ Q) : p ∈ pd Q := by
  classical
  refine mem_biUnion.mpr ⟨p.natDegree, mem_range.mpr (Nat.lt_succ_of_le
    (natDegree_le_of_dvd hd hQ)), mem_filter.mpr ⟨?_,hd⟩⟩
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _, (by rw [mono_spec hp]; exact hi)⟩,mono_spec hp⟩

theorem disjoint_core {F D : Polynomial K} (hF : F.Monic) (hD : D.Monic)
    (hf : ∀ p : Polynomial K, p.Monic → Irreducible p → p ∣ D → ¬ (p^2 ∣ F)) :
    let rad := ∏ p ∈ pd D, p
    let g := GCDMonoid.gcd F rad
    let J := F / g
    J.Monic ∧ IsCoprime J D ∧
      J.resultant (derivative (D * F)) =
        J.resultant (D * g) * J.resultant (derivative J) ∧
      IsUnit (J.resultant (D * g)) := by
  classical
  intro rad g J
  have hg : g.Monic := gcd_monic hF.ne_zero rad
  have hgF : g ∣ F := GCDMonoid.gcd_dvd_left _ _
  have hgR : g ∣ rad := GCDMonoid.gcd_dvd_right _ _
  have hJ : J.Monic := monic_div hF hg hgF
  have hgj : g * J = F := EuclideanDomain.mul_div_cancel' hg.ne_zero hgF
  have hd (p : Polynomial K) (hp : p.Monic) (hi : Irreducible p) (hpJ : p ∣ J) :
      ¬ p ∣ D := by
    intro hpd
    have hpr : p ∣ rad := Finset.dvd_prod_of_mem (fun q => q) (in_pd hD.ne_zero hp hi hpd)
    have hpg : p ∣ g := GCDMonoid.dvd_gcd ((dvd_mul_of_dvd_right hpJ g).trans (dvd_of_eq hgj)) hpr
    exact hf p hp hi hpd (by rw [← hgj, sq]; exact mul_dvd_mul hpg hpJ)
  have hc : IsCoprime J D := by
    apply isCoprime_of_dvd _ _ (fun h => hJ.ne_zero h.1)
    intro z hz _ hzJ hzD
    obtain ⟨p,hp,hi,hpz⟩ := exists_monic_irreducible_factor z hz
    exact hd p hp hi (hpz.trans hzJ) (hpz.trans hzD)
  have hc' : IsCoprime J g := by
    apply isCoprime_of_dvd _ _ (fun h => hJ.ne_zero h.1)
    intro z hz _ hzJ hzg
    obtain ⟨p,hp,hi,hpz⟩ := exists_monic_irreducible_factor z hz
    have hpr : p ∣ rad := hpz.trans (hzg.trans hgR)
    have find (s : Finset (Polynomial K)) (hs : p ∣ ∏ a ∈ s, a) : ∃ a ∈ s, p ∣ a := by
      induction s using Finset.induction_on with
      | empty => rw [prod_empty] at hs; exact (hi.not_isUnit (isUnit_iff_dvd_one.mpr hs)).elim
      | @insert a s ha ih =>
        rw [prod_insert ha] at hs
        rcases hi.prime.dvd_or_dvd hs with hv | hv
        · exact ⟨a,mem_insert_self _ _,hv⟩
        · obtain ⟨b,hb,hpb⟩ := ih hv
          exact ⟨b,mem_insert_of_mem hb,hpb⟩
    obtain ⟨q,hq,hpq⟩ := find (pd D) hpr
    obtain ⟨_,_,hy⟩ := mem_biUnion.mp hq
    exact hd p hp hi (hpz.trans hzJ) (hpq.trans (mem_filter.mp hy).2)
  refine ⟨hJ,hc,?_,isUnit_iff_ne_zero.mpr (resultant_ne_zero _ _ (hc.mul_right hc'))⟩
  rw [show D * F = (D * g) * J by rw [mul_assoc,hgj],res_derivative hJ]

end
end CubeProof


open CubeProof
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem Conjectures.TwinPrimes.FqChar3ConicLiouvilleCubeAlignmentV2 : ((
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3],
  let q : ℕ := Fintype.card K;
  let poly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicPoly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => Polynomial.X ^ k + poly k c;
  let irrOfDeg : ℕ → Finset (Polynomial K) := fun d =>
    (@Finset.filter (Fin d → K) (fun c => Irreducible (monicPoly d c))
      (Classical.decPred _) Finset.univ).image (monicPoly d);
  let primesDiv : Polynomial K → Finset (Polynomial K) := fun Q =>
    Finset.biUnion (Finset.range (Q.natDegree + 1)) (fun d =>
      @Finset.filter (Polynomial K) (fun p => p ∣ Q) (Classical.decPred _) (irrOfDeg d));
  (∀ (mu lam : Polynomial K → ℤ),
    (∀ f : Polynomial K,
      (f = 0 → mu f = 0 ∧ lam f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0) ∧
        (lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card))) →
    (∀ F : Polynomial K, F ≠ 0 →
      lam F = ∑ d ∈ Finset.range (F.natDegree / 2 + 1),
        ∑ c : Fin d → K,
          @ite ℤ ((monicPoly d c) ^ 2 ∣ F) (Classical.propDecidable _) (mu (F / (monicPoly d c) ^ 2)) 0) ∧
    (∀ L : ℕ,
      (∑ d₁ ∈ Finset.range (L + 1), ∑ d₂ ∈ Finset.range (L + 1),
        ∑ c₁ : Fin d₁ → K, ∑ c₂ : Fin d₂ → K,
          (q : ℝ) ^ (-(2 * (GCDMonoid.lcm (monicPoly d₁ c₁) (monicPoly d₂ c₂)).natDegree : ℤ)))
        ≤ (1 - (q : ℝ)⁻¹) ^ (-3 : ℤ))) ∧
  (∀ (A B h π G α₀ x : Polynomial K),
    A.Monic → B.Monic →
    let g : Polynomial K := GCDMonoid.gcd A B;
    let A₁ : Polynomial K := A / g;
    let B₁ : Polynomial K := B / g;
    let s : Polynomial K := A₁ * B₁;
    g ^ 2 ∣ h →
    let h₁ : Polynomial K := h / g ^ 2;
    let α₁ : Polynomial K := (A₁ ^ 2 * α₀ + h₁) / B₁ ^ 2;
    B₁ ^ 2 ∣ (A₁ ^ 2 * α₀ + h₁) →
    let F₀ : Polynomial K := B₁ ^ 2 * G + α₀;
    let F₁ : Polynomial K := A₁ ^ 2 * G + α₁;
    let U : Polynomial K := Polynomial.derivative (π * G);
    let C₀ : Polynomial K := Polynomial.derivative (B₁ * π * F₀);
    let C₁ : Polynomial K := Polynomial.derivative (A₁ * π * F₁);
    let R₀ : Polynomial K := A₁ ^ 3 * C₀;
    let R₁ : Polynomial K := B₁ ^ 3 * C₁;
    (R₀ = s ^ 3 * U + Polynomial.derivative (A₁ ^ 3 * B₁ * π * α₀)) ∧
    (R₁ = s ^ 3 * U + Polynomial.derivative (B₁ ^ 3 * A₁ * π * α₁)) ∧
    (R₁ - R₀ = Polynomial.derivative (π * s * h₁)) ∧
    (∀ (Qstar π₀ Δπ : Polynomial K),
      π - π₀ = (s * Qstar) ^ 3 * Δπ →
      Polynomial.derivative (A₁ ^ 3 * B₁ * π * α₀) -
          Polynomial.derivative (A₁ ^ 3 * B₁ * π₀ * α₀) =
        (s * Qstar) ^ 3 * Polynomial.derivative (A₁ ^ 3 * B₁ * Δπ * α₀)) ∧
    (let G' : Polynomial K := G + π ^ 2 * x ^ 3;
     let F₀' : Polynomial K := B₁ ^ 2 * G' + α₀;
     let F₁' : Polynomial K := A₁ ^ 2 * G' + α₁;
     F₀' = F₀ + B₁ ^ 2 * π ^ 2 * x ^ 3 ∧
     F₁' = F₁ + A₁ ^ 2 * π ^ 2 * x ^ 3 ∧
     Polynomial.derivative (π * G') = U ∧
     Polynomial.derivative (B₁ * π * F₀') = C₀ ∧
     Polynomial.derivative (A₁ * π * F₁') = C₁)) ∧
  (∀ (L π F : Polynomial K),
    L.Monic → π.Monic → Squarefree π → F.Monic →
    (∀ p : Polynomial K, p.Monic → Irreducible p → p ∣ L * π → ¬(p ^ 2 ∣ F)) →
    let radLP : Polynomial K := ∏ p ∈ primesDiv (L * π), p;
    let g_i : Polynomial K := GCDMonoid.gcd F radLP;
    let J_i : Polynomial K := F / g_i;
    let C_i : Polynomial K := Polynomial.derivative (L * π * F);
    J_i.Monic ∧ IsCoprime J_i (L * π) ∧
    Polynomial.resultant J_i C_i =
      Polynomial.resultant J_i (L * π * g_i) * Polynomial.resultant J_i (Polynomial.derivative J_i) ∧
    IsUnit (Polynomial.resultant J_i (L * π * g_i)))
)) := by
  classical
  intro K fld fi de ch q poly monicPoly irrOfDeg primesDiv
  refine ⟨?_,?_,?_⟩
  · intro mu lam hf
    exact ⟨peel mu lam (fun f => (hf f).2), lcm_bound (K := K)⟩
  · intro A B h π G α₀ x _ hB g A₁ B₁ s _ h₁ α₁ hd
    have hg : g ≠ 0 := ne_zero_of_dvd_ne_zero hB.ne_zero (GCDMonoid.gcd_dvd_right A B)
    have hgb : g * B₁ = B := EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_right A B)
    have hB₁ : B₁ ≠ 0 := fun h₀ => hB.ne_zero (by rw [← hgb,h₀,mul_zero])
    exact align A₁ B₁ h₁ π G α₀ α₁ x (EuclideanDomain.mul_div_cancel' (pow_ne_zero 2 hB₁) hd)
  · intro L π F hL hπ _ hF hf
    exact disjoint_core hF (hL.mul hπ) hf
