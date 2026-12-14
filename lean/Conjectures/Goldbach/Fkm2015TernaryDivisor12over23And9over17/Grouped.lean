import Mathlib

/-! Two finite Abel transformations. Grouping the product variable before
Cauchy costs a uniform upper bound for the divisor function. -/
noncomputable section
open Finset
namespace Dwork.FKM

private theorem grouped_abel (D : ℕ) (F H : ℕ → ℂ) (h : F (D+1) = 0) :
    (∑ u ∈ Icc 1 D, F u * H u) =
      ∑ B ∈ Icc 1 D, (F B - F (B+1)) * ∑ u ∈ Icc 1 B, H u := by
  symm
  calc
    _ = ∑ B ∈ Icc 1 D, ∑ u ∈ Icc 1 D,
        if u ≤ B then (F B - F (B+1)) * H u else 0 := by
      refine sum_congr rfl fun B hB => ?_
      have hle := (mem_Icc.mp hB).2
      have hs : ((Icc 1 D).filter fun u => u ≤ B) = Icc 1 B := by
        ext u
        simp only [mem_filter,mem_Icc]
        omega
      rw [mul_sum, ← sum_filter, hs]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun u hu => ?_
      obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hu
      have hs : ((Icc 1 D).filter fun B => u ≤ B) = Icc u D := by
        ext B
        simp only [mem_filter,mem_Icc]
        omega
      rw [← sum_filter, hs, ← sum_mul]
      have e := sum_Icc_sub hu₂ (fun j => -F j)
      simp only [neg_sub_neg, h, neg_zero, zero_sub, neg_neg] at e
      rw [e]

private theorem grouped_abel2 (D : ℕ) (F G K : ℕ → ℂ)
    (hF : F (D+1) = 0) (hG : G (D+1) = 0) :
    (∑ u ∈ Icc 1 D, ∑ v ∈ Icc 1 D, F u * G v * K (u*v)) =
      ∑ B ∈ Icc 1 D, ∑ E ∈ Icc 1 D, ∑ u ∈ Icc 1 B, ∑ v ∈ Icc 1 E,
        (F B - F (B+1)) * (G E - G (E+1)) * K (u*v) := by
  calc
    _ = ∑ u ∈ Icc 1 D, F u * ∑ v ∈ Icc 1 D, G v * K (u*v) := by
      simp only [mul_assoc,mul_sum]
    _ = _ := by
      rw [grouped_abel D F _ hF]
      refine sum_congr rfl fun B _ => ?_
      simp_rw [grouped_abel D G _ hG]
      rw [sum_comm]
      simp only [mul_sum,mul_assoc]

private theorem grouped_fiber {B E w : ℕ} (hw : w ≠ 0) :
    (((Icc 1 B ×ˢ Icc 1 E).filter fun z => z.1*z.2 = w).card) ≤ w.divisors.card := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro z hz
    have h := (mem_filter.mp hz).2
    exact Nat.mem_divisors.mpr ⟨⟨z.2,h.symm⟩,hw⟩
  · rintro ⟨u,v⟩ h ⟨a,b⟩ h' he
    change u = a at he
    subst a
    have hu : 0 < u := (mem_Icc.mp (mem_product.mp (mem_filter.mp h).1).1).1
    exact Prod.ext rfl (Nat.mul_left_cancel hu
      ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm))

theorem grouped_cauchy {B E : ℕ} (H : ℕ → ℂ) {Z C : ℝ} (hz : 0 ≤ Z) (hc : 0 ≤ C)
    (hd : ∀ n ∈ Icc 1 (B*E), (n.divisors.card : ℝ) ≤ Z)
    (hH : (∑ w ∈ Icc 1 (B*E), ‖H w‖^2) ≤ C^2) :
    ‖∑ u ∈ Icc 1 B, ∑ v ∈ Icc 1 E, H (u*v)‖ ≤ Z * (Real.sqrt ((B:ℝ)*E) * C) := by
  let S := Icc 1 B ×ˢ Icc 1 E
  have hm : ∀ z ∈ S, z.1*z.2 ∈ Icc 1 (B*E) := by
    intro z hz'
    obtain ⟨hu,hv⟩ := mem_product.mp hz'
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hu
    obtain ⟨h₃,h₄⟩ := mem_Icc.mp hv
    exact mem_Icc.mpr ⟨Nat.mul_pos h₁ h₃,Nat.mul_le_mul h₂ h₄⟩
  have hcauchy : (∑ w ∈ Icc 1 (B*E), ‖H w‖) ≤ Real.sqrt ((B:ℝ)*E) * C := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have ht := sum_mul_sq_le_sq_mul_sq (Icc 1 (B*E)) (fun _ => (1:ℝ)) (fun w => ‖H w‖)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,
      Nat.add_sub_cancel,Nat.cast_mul] at ht
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact ht.trans (mul_le_mul_of_nonneg_left hH (by positivity))
  rw [← sum_product']
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hcauchy hz))
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  refine sum_le_sum fun w hw => ?_
  have hw0 : 0 < w := (mem_Icc.mp hw).1
  let T := S.filter fun z => z.1*z.2 = w
  have hcard : (T.card:ℝ) ≤ Z :=
    (Nat.cast_le.mpr (grouped_fiber (B := B) (E := E) hw0.ne')).trans (hd w hw)
  calc
    _ = ∑ _ ∈ T, ‖H w‖ := sum_congr rfl fun z hz' => by rw [(mem_filter.mp hz').2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (norm_nonneg _)

private theorem grouped_coeff {ι : Type*} {I : Finset ι} {A : ι → ℂ} {a : ℝ}
    (ha : 0 ≤ a) (hA : ∀ i ∈ I, ‖A i‖ ≤ a) :
    ∃ β : ι → ℂ, (∀ i ∈ I, ‖β i‖ ≤ 1) ∧ ∀ i ∈ I, A i = (a:ℂ)*β i := by
  rcases ha.eq_or_lt with h|h
  · subst a
    refine ⟨fun _ => 0,fun _ _ => by simp,?_⟩
    intro i hi
    rw [Complex.ofReal_zero,zero_mul]
    exact norm_le_zero_iff.mp (hA i hi)
  refine ⟨fun i => A i / (a:ℂ), ?_, ?_⟩
  · intro i hi
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h, div_le_one h]
    exact hA i hi
  intro i _
  rw [mul_div_cancel₀ _ (by exact_mod_cast h.ne')]

private theorem grouped_rectangle {ι : Type*} (I : Finset ι) {A : ι → ℂ} (K : ι → ℕ → ℂ)
    {B E : ℕ} {a Z C : ℝ} (ha : 0 ≤ a) (hA : ∀ i ∈ I, ‖A i‖ ≤ a)
    (hz : 0 ≤ Z) (hc : 0 ≤ C) (hd : ∀ n ∈ Icc 1 (B*E), (n.divisors.card : ℝ) ≤ Z)
    (hK : ∀ β : ι → ℂ, (∀ i ∈ I, ‖β i‖ ≤ 1) →
      (∑ w ∈ Icc 1 (B*E), ‖∑ i ∈ I, β i * K i w‖^2) ≤ C^2) :
    ‖∑ i ∈ I, ∑ u ∈ Icc 1 B, ∑ v ∈ Icc 1 E, A i * K i (u*v)‖ ≤
      a * (Z * (Real.sqrt ((B:ℝ)*E) * C)) := by
  obtain ⟨β,hβ,e⟩ := grouped_coeff ha hA
  have eq : (∑ i ∈ I, ∑ u ∈ Icc 1 B, ∑ v ∈ Icc 1 E, A i * K i (u*v)) =
      (a:ℂ) * ∑ u ∈ Icc 1 B, ∑ v ∈ Icc 1 E, ∑ i ∈ I, β i * K i (u*v) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [e i hi,mul_assoc]
  rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left
    (grouped_cauchy (fun w => ∑ i ∈ I, β i * K i w) hz hc hd (hK β hβ)) ha

private theorem grouped_distrib (S : Finset ℕ) (L : ℝ) (f g : ℕ → ℝ) :
    (∑ u ∈ S, ∑ v ∈ S, L * f u * g v) = L * (∑ u ∈ S, f u) * (∑ v ∈ S, g v) := by
  rw [mul_sum S f L, sum_mul]
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

theorem grouped {ι : Type*} (I : Finset ι) (D : ℕ)
    (F G K : ι → ℕ → ℂ) (f g : ℕ → ℝ) (Z L₁ L₂ : ℝ)
    (hZ : 1 ≤ Z) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hd : ∀ n ∈ Icc 1 (D^2), (n.divisors.card : ℝ) ≤ Z)
    (hF : ∀ i ∈ I, F i (D+1) = 0) (hG : ∀ i ∈ I, G i (D+1) = 0)
    (hf : ∀ u ∈ Icc 1 D, 0 ≤ f u) (hg : ∀ v ∈ Icc 1 D, 0 ≤ g v)
    (hdf : ∀ i ∈ I, ∀ u ∈ Icc 1 D, ‖F i u - F i (u+1)‖ ≤ f u)
    (hdg : ∀ i ∈ I, ∀ v ∈ Icc 1 D, ‖G i v - G i (v+1)‖ ≤ g v)
    (hK : ∀ B ∈ Icc 1 D, ∀ E ∈ Icc 1 D, ∀ β : ι → ℂ, (∀ i ∈ I, ‖β i‖ ≤ 1) →
      (∑ w ∈ Icc 1 (B*E), ‖∑ i ∈ I, β i * K i w‖^2) ≤
        (L₁ * Real.sqrt ((B:ℝ)*E) + L₂)^2) :
    ‖∑ i ∈ I, ∑ u ∈ Icc 1 D, ∑ v ∈ Icc 1 D, F i u * G i v * K i (u*v)‖ ≤
      Z * (L₁ * (∑ u ∈ Icc 1 D, (u:ℝ)*f u) * (∑ v ∈ Icc 1 D, (v:ℝ)*g v) +
        L₂ * (∑ u ∈ Icc 1 D, Real.sqrt u * f u) * (∑ v ∈ Icc 1 D, Real.sqrt v * g v)) := by
  have hZ₀ := zero_le_one.trans hZ
  have heq : (∑ i ∈ I, ∑ u ∈ Icc 1 D, ∑ v ∈ Icc 1 D, F i u * G i v * K i (u*v)) =
      ∑ B ∈ Icc 1 D, ∑ E ∈ Icc 1 D, ∑ i ∈ I, ∑ u ∈ Icc 1 B, ∑ v ∈ Icc 1 E,
        (F i B - F i (B+1)) * (G i E - G i (E+1)) * K i (u*v) := by
    refine (sum_congr rfl fun i hi => grouped_abel2 D (F i) (G i) (K i) (hF i hi) (hG i hi)).trans ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [heq]
  calc
    _ ≤ ∑ B ∈ Icc 1 D, ∑ E ∈ Icc 1 D,
        Z * (L₁ * ((B:ℝ)*f B) * ((E:ℝ)*g E) +
          L₂ * (Real.sqrt B * f B) * (Real.sqrt E * g E)) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun B hB =>
        (norm_sum_le _ _).trans (sum_le_sum fun E hE => ?_))
      have hA (i : ι) (hi : i ∈ I) :
          ‖(F i B - F i (B+1)) * (G i E - G i (E+1))‖ ≤ f B * g E := by
        rw [norm_mul]
        exact mul_le_mul (hdf i hi B hB) (hdg i hi E hE) (norm_nonneg _) (hf B hB)
      have hBE : B*E ≤ D^2 := by
        rw [sq]
        exact Nat.mul_le_mul (mem_Icc.mp hB).2 (mem_Icc.mp hE).2
      have hdiv (n : ℕ) (hn : n ∈ Icc 1 (B*E)) : (n.divisors.card : ℝ) ≤ Z :=
        hd n (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans hBE⟩)
      refine (grouped_rectangle I K (mul_nonneg (hf B hB) (hg E hE)) hA hZ₀
        (show 0 ≤ L₁ * Real.sqrt ((B:ℝ)*E) + L₂ by positivity)
        hdiv (hK B hB E hE)).trans_eq ?_
      have hs : (Real.sqrt ((B:ℝ)*E))^2 = (B:ℝ)*E := Real.sq_sqrt (by positivity)
      rw [mul_add (Real.sqrt ((B:ℝ)*E)), mul_left_comm (Real.sqrt ((B:ℝ)*E)) L₁,
        ← sq, hs, Real.sqrt_mul (Nat.cast_nonneg B)]
      ring
    _ = _ := by
      simp_rw [← mul_sum, sum_add_distrib]
      rw [grouped_distrib, grouped_distrib]

end Dwork.FKM
