import Mathlib
open Finset
open scoped Classical

namespace HeckeLocal

abbrev Triple := Σ _ : ℕ × ℕ, ℕ

def row (d U V h : ℕ) : Finset Triple :=
  ((Icc 1 U) ×ˢ (Icc 1 V)).sigma fun p =>
    (Nat.gcd p.1 p.2).divisors.filter (fun w =>
      Nat.Coprime w d ∧ p.1*p.2 = h*w^2)

def key (z : Triple) := (z.1.1 / z.2, z.1.2 / z.2)
noncomputable def en (U : ℕ) (a : ℕ → ℂ) (x : ℕ) :=
  ∑ l ∈ (Icc 1 U).filter (fun l => x ∣ l), ‖a l‖^2

variable {d U V h : ℕ} {a b : ℕ → ℂ} {z : Triple} {p : ℕ × ℕ}

lemma coord (hz : z ∈ row d U V h) :
    z.1.1 ∈ Icc 1 U ∧ z.1.2 ∈ Icc 1 V ∧ 0 < z.2 ∧
    (key z).1 * z.2 = z.1.1 ∧ (key z).2 * z.2 = z.1.2 ∧
    (key z).1 * (key z).2 = h := by
  obtain ⟨hp,hw⟩ := mem_sigma.mp hz
  obtain ⟨hl,hv⟩ := mem_product.mp hp
  obtain ⟨hd,_,he⟩ := mem_filter.mp hw
  have hw0 := Nat.pos_of_mem_divisors hd
  have hi := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hd)
  have h1 : (key z).1 * z.2 = z.1.1 := Nat.div_mul_cancel hi.1
  have h2 : (key z).2 * z.2 = z.1.2 := Nat.div_mul_cancel hi.2
  refine ⟨hl,hv,hw0,h1,h2,Nat.eq_of_mul_eq_mul_right (pow_pos hw0 2) ?_⟩
  change _ = h*z.2^2
  rw [←he,←h1,←h2,pow_two,mul_mul_mul_comm]

def fiber (d U V h : ℕ) (p : ℕ × ℕ) := (row d U V h).filter (fun z => key z = p)

lemma fcoord (hz : z ∈ fiber d U V h p) :
    z.1.1 ∈ Icc 1 U ∧ z.1.2 ∈ Icc 1 V ∧
    p.1*z.2 = z.1.1 ∧ p.2*z.2 = z.1.2 := by
  obtain ⟨hs,rfl⟩ := mem_filter.mp hz
  obtain ⟨h1,h2,_,h3,h4,_⟩ := coord hs
  exact ⟨h1,h2,h3,h4⟩

lemma weq {y : Triple} (hz : z ∈ fiber d U V h p)
    (hy : y ∈ fiber d U V h p) (he : z.2 = y.2) : z = y := by
  obtain ⟨_,_,h1,h2⟩ := fcoord hz
  obtain ⟨_,_,h3,h4⟩ := fcoord hy
  rw [he,h3] at h1
  rw [he,h4] at h2
  exact Sigma.ext (Prod.ext h1.symm h2.symm) (heq_of_eq he)

lemma pair_bound (d U V : ℕ) (a b : ℕ → ℂ) (hp : p ∈ h.divisorsAntidiagonal) :
    ‖∑ z ∈ fiber d U V h p, a z.1.1 * b z.1.2‖^2 ≤ en U a p.1 * en V b p.2 := by
  let S := fiber d U V h p
  have hx := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)
  have hy := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
  have ha : (∑ z ∈ S, ‖a z.1.1‖^2) ≤ en U a p.1 := by
    have hi : Set.InjOn (fun z : Triple => z.1.1) (↑S) := by
      intro z hz w hw he
      apply weq hz hw
      exact Nat.eq_of_mul_eq_mul_left hx ((fcoord hz).2.2.1.trans (he.trans (fcoord hw).2.2.1.symm))
    rw [←sum_image (f := fun l => ‖a l‖^2) hi]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨(fcoord hz).1,⟨z.2,(fcoord hz).2.2.1.symm⟩⟩
  have hb : (∑ z ∈ S, ‖b z.1.2‖^2) ≤ en V b p.2 := by
    have hi : Set.InjOn (fun z : Triple => z.1.2) (↑S) := by
      intro z hz w hw he
      apply weq hz hw
      exact Nat.eq_of_mul_eq_mul_left hy ((fcoord hz).2.2.2.trans (he.trans (fcoord hw).2.2.2.symm))
    rw [←sum_image (f := fun l => ‖b l‖^2) hi]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨(fcoord hz).2.1,⟨z.2,(fcoord hz).2.2.2.symm⟩⟩
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact (sum_mul_sq_le_sq_mul_sq S (fun z => ‖a z.1.1‖) (fun z => ‖b z.1.2‖)).trans
    (mul_le_mul ha hb (sum_nonneg fun _ _ => sq_nonneg _)
      ((sum_nonneg fun _ _ => sq_nonneg _).trans ha))

lemma one_row (d U V : ℕ) (a b : ℕ → ℂ) (hh : 0 < h) :
    ‖∑ l ∈ Icc 1 U, ∑ v ∈ Icc 1 V,
        ∑ _w ∈ (Nat.gcd l v).divisors.filter (fun w : ℕ =>
          Nat.Coprime w d ∧ l*v = h*w^2), a l * b v‖^2 / (h.divisors.card:ℝ) ≤
    ∑ p ∈ h.divisorsAntidiagonal, en U a p.1 * en V b p.2 := by
  have he : (∑ z ∈ row d U V h, a z.1.1 * b z.1.2) =
      ∑ l ∈ Icc 1 U, ∑ v ∈ Icc 1 V,
        ∑ _w ∈ (Nat.gcd l v).divisors.filter (fun w : ℕ =>
          Nat.Coprime w d ∧ l*v = h*w^2), a l * b v := by
    unfold row
    rw [sum_sigma,sum_product]
  have hm (z) (hz : z ∈ row d U V h) : key z ∈ h.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨(coord hz).2.2.2.2.2,hh.ne'⟩
  let g := fun p => ∑ z ∈ fiber d U V h p, a z.1.1 * b z.1.2
  have hp : 0 < (h.divisors.card:ℝ) := by
    exact_mod_cast card_pos.mpr ⟨h,Nat.mem_divisors_self _ hh.ne'⟩
  rw [←he,←sum_fiberwise_of_maps_to hm,div_le_iff₀ hp,mul_comm]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine (sq_sum_le_card_mul_sum_sq (s:=h.divisorsAntidiagonal) (f:=fun p => ‖g p‖)).trans ?_
  rw [show h.divisorsAntidiagonal.card = h.divisors.card by
    rw [←Nat.map_div_right_divisors,card_map]]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => pair_bound d U V a b hp) hp.le

lemma sum_en {B : ℕ} (hB : U ≤ B) (a : ℕ → ℂ) :
    (∑ x ∈ Icc 1 B, en U a x) =
      ∑ l ∈ Icc 1 U, (l.divisors.card:ℝ) * ‖a l‖^2 := by
  simp only [en,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  obtain ⟨hl,hu⟩ := mem_Icc.mp hl
  have he : (Icc 1 B).filter (fun x => x ∣ l) = l.divisors := by
    ext x
    exact ⟨fun hx => Nat.mem_divisors.mpr ⟨(mem_filter.mp hx).2,by omega⟩,
      fun hx => mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hx,
        (Nat.le_of_dvd hl (Nat.dvd_of_mem_divisors hx)).trans (hu.trans hB)⟩,Nat.dvd_of_mem_divisors hx⟩⟩
  rw [←sum_filter,he,sum_const,nsmul_eq_mul]

lemma all_pairs (U V : ℕ) (a b : ℕ → ℂ) :
    (∑ h ∈ Icc 1 (U*V), ∑ p ∈ h.divisorsAntidiagonal, en U a p.1 * en V b p.2) ≤
    (∑ l ∈ Icc 1 U, (l.divisors.card:ℝ) * ‖a l‖^2) *
      (∑ v ∈ Icc 1 V, (v.divisors.card:ℝ) * ‖b v‖^2) := by
  let B := U*V + U + V
  let S := Icc 1 B ×ˢ Icc 1 B
  let g := fun p : ℕ × ℕ => en U a p.1 * en V b p.2
  have he (h) (hh : h ∈ Icc 1 (U*V)) : h.divisorsAntidiagonal =
      S.filter (fun p => p.1*p.2=h) := by
    have hp := mem_Icc.mp hh
    have hm {x : ℕ} (h : x ∈ h.divisors) : x ∈ Icc 1 B :=
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h, (Nat.le_of_dvd hp.1 (Nat.dvd_of_mem_divisors h)).trans
        (by unfold B;omega)⟩
    ext p
    exact ⟨fun hx => mem_filter.mpr ⟨mem_product.mpr ⟨hm (Nat.fst_mem_divisors_of_mem_antidiagonal hx),
      hm (Nat.snd_mem_divisors_of_mem_antidiagonal hx)⟩,(Nat.mem_divisorsAntidiagonal.mp hx).1⟩,
      fun hx => Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hx).2,by omega⟩⟩
  rw [←sum_en (B:=B) (by unfold B;omega : U ≤ B),←sum_en (B:=B) (by unfold B;omega : V ≤ B)]
  calc
    _ = ∑ h ∈ Icc 1 (U*V), ∑ p ∈ S with p.1*p.2=h, g p :=
      sum_congr rfl fun h hh => by rw [he h hh]
    _ = ∑ p ∈ S with p.1*p.2 ∈ Icc 1 (U*V), g p :=
      sum_fiberwise_eq_sum_filter S _ (fun p => p.1*p.2) g
    _ ≤ ∑ p ∈ S, g p := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
    _ = _ := by unfold S g;rw [sum_product,sum_mul_sum]

end HeckeLocal
open HeckeLocal
theorem Conjectures.Goldbach.FixedEvenHeckeContractionReciprocalDivisorEnergy : (by
  classical
  exact ∀ (d U V : ℕ) (a b : ℕ → ℂ), 0 < d →
    let D := fun (α β : ℕ → ℂ) (M N h : ℕ) =>
      ∑ l ∈ Finset.Icc 1 M, ∑ v ∈ Finset.Icc 1 N,
        ∑ _w ∈ (Nat.gcd l v).divisors.filter (fun w : ℕ =>
          Nat.Coprime w d ∧ l*v = h*w^2), α l * β v
    let τ := fun n : ℕ => (n.divisors.card : ℝ)
    let P := (∑ l ∈ Finset.Icc 1 U, τ l * ‖a l‖^2) *
      (∑ v ∈ Finset.Icc 1 V, τ v * ‖b v‖^2)
    (∑ h ∈ Finset.Icc 1 (U*V), ‖D a b U V h‖^2 / τ h) ≤ P ∧
    (∀ R : ℝ, 0 ≤ R → (∀ h ∈ Finset.Icc 1 (U*V), τ h ≤ R) →
      (∑ h ∈ Finset.Icc 1 (U*V), ‖D a b U V h‖^2) ≤ R*P)) := by
  classical
  intro d U V a b hd D τ P
  have hf : (∑ h ∈ Icc 1 (U*V), ‖D a b U V h‖^2 / τ h) ≤ P :=
    (sum_le_sum (fun h hh => one_row d U V a b (mem_Icc.mp hh).1)).trans (all_pairs U V a b)
  refine ⟨hf,?_⟩
  intro R hr hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf hr)
  rw [mul_sum]
  refine sum_le_sum fun h hh => ?_
  have hp : 0 < τ h := by
    unfold τ
    exact_mod_cast card_pos.mpr ⟨h,Nat.mem_divisors_self _ (by have := mem_Icc.mp hh;omega)⟩
  exact (le_of_eq (mul_div_cancel₀ (‖D a b U V h‖^2) hp.ne').symm).trans
    (mul_le_mul_of_nonneg_right (hm h hh) (by positivity))
