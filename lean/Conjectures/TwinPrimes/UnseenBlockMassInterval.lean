import Mathlib

theorem Conjectures.TwinPrimes.UnseenBlockMassInterval : (by
  classical
  exact
    ∀ (n : ℕ) (μ : Fin n → ℝ) (P C : Finset (Fin n)) (c : ℝ),
    (∀ i, 0 ≤ μ i) → Disjoint P C → (∑ i ∈ P, μ i)=1 → (∑ i ∈ C, μ i)=c → 0 < c →
    let m := fun f : Fin n → ℝ => ∑ i, μ i*f i
    let b := fun (B : Fin n → Fin n → ℝ) (f g : Fin n → ℝ) => ∑ i, ∑ j, B i j*f i*g j
    let p := fun i => if i ∈ P then (1:ℝ) else 0
    ∀ t : ℝ, ((∃ B : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ B i j) ∧ b B p p = t ∧
     ∀ f g : Fin n → ℝ, (∃ z : ℝ, ∀ i ∈ P ∪ C, f i = z) → b B f g = m f * m g ∧ b B g f = m f * m g) ↔
    max 0 (1-c^2) ≤ t ∧ t ≤ 1+c)) := by
  intro n μ P C c hμ hdis hP hC hc m b p t
  let q := fun i => if i ∈ C then (1 : ℝ) else 0
  have hp : m p = 1 := by
    simpa [m, p, mul_ite, ← Finset.sum_filter] using hP
  have hq : m q = c := by
    simpa [m, q, mul_ite, ← Finset.sum_filter] using hC
  have hpc : ∀ i ∈ P, i ∉ C := Finset.disjoint_left.mp hdis
  constructor
  · rintro ⟨B,hB,ht,h⟩
    have hp0 (i) : 0 ≤ p i := by simp [p]; split <;> norm_num
    have hq0 (i) : 0 ≤ q i := by simp [q]; split <;> norm_num
    have hm : m (p+q) = 1+c := by
      rw [← hp, ← hq]
      simp only [m, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hcst : ∃ z : ℝ, ∀ i ∈ P ∪ C, (p+q) i = z := by
      refine ⟨1,fun i hi => ?_⟩
      rcases Finset.mem_union.mp hi with hi|hi
      · simp [p,q,hi,hpc i hi]
      · have hni : i ∉ P := fun h => hpc i h hi
        simp [p,q,hni,hi]
    have hb (f g : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
        0 ≤ b B f g :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hB i j) (hf i)) (hg j)
    have h1 := (h (p+q) p hcst).1
    have h2 := (h (p+q) q hcst).2
    rw [hm,hp] at h1
    rw [hm,hq] at h2
    have ha : b B (p+q) p = b B p p + b B q p := by
      simp only [b, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    have hd : b B q (p+q) = b B q p + b B q q := by
      simp only [b, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    refine ⟨max_le (ht ▸ hb p p hp0 hp0) ?_, ?_⟩
    · linarith only [ha, hd, h1, h2, ht, hb q q hq0 hq0]
    · linarith only [ha, h1, ht, hb q p hq0 hp0]
  · rintro ⟨hlo, hhi⟩
    obtain ⟨ht, ht'⟩ := max_le_iff.mp hlo
    let s := fun i => c*p i - q i
    have hs (i) : s i = c ∨ s i = -1 ∨ s i = 0 := by
      by_cases hi : i ∈ P
      · simp [s,p,q,hi,hpc i hi]
      · by_cases hi' : i ∈ C <;> simp [s,p,q,hi,hi']
    let B := fun i j => μ i * μ j * ((c^2 + (t-1)*s i*s j)/c^2)
    have hB (i j) : 0 ≤ B i j := by
      refine mul_nonneg (mul_nonneg (hμ i) (hμ j)) (div_nonneg ?_ (sq_nonneg c))
      rcases hs i with h|h|h <;> rcases hs j with k|k|k <;> rw [h,k] <;>
        nlinarith only [ht', sq_nonneg c, mul_nonneg ht (sq_nonneg c),
          mul_nonneg hc.le (sub_nonneg.mpr hhi)]
    have splitSum (f : Fin n → ℝ) :
        m (s*f) = c * (∑ i ∈ P, μ i*f i) - ∑ i ∈ C, μ i*f i := by
      have eq (i) : μ i * (s i * f i) =
          c * (if i ∈ P then μ i*f i else 0) - (if i ∈ C then μ i*f i else 0) := by
        simp only [s,p,q]
        split_ifs <;> ring
      simp only [m,Pi.mul_apply,eq,Finset.sum_sub_distrib,← Finset.mul_sum]
      simp
    have formula (f g : Fin n → ℝ) :
        b B f g = m f * m g + ((t-1)/c^2)*(m (s*f)*m (s*g)) := by
      calc
        b B f g = ∑ i, ∑ j, ((μ i*f i)*(μ j*g j)+
            ((t-1)/c^2)*((μ i*(s i*f i))*(μ j*(s j*g j)))) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          dsimp [B]
          field_simp
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, m, Pi.mul_apply]
    refine ⟨B,hB,?_,?_⟩
    · have hsp : m (s*p) = c := by
        rw [splitSum]
        have h0 : ∑ i ∈ C, μ i*p i = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hni : i ∉ P := fun h => hpc i h hi
          simp [p,hni]
        have h1 : ∑ i ∈ P, μ i*p i = 1 := by
          exact (Finset.sum_congr rfl fun i hi => show μ i*p i = μ i by simp [p,hi]).trans hP
        rw [h0,h1]
        ring
      rw [formula,hp,hsp]
      field_simp
      ring
    · rintro f g ⟨z,hz⟩
      have hsf : m (s*f) = 0 := by
        rw [splitSum]
        have aux (A : Finset (Fin n)) (ha : A ⊆ P ∪ C) :
            ∑ i ∈ A, μ i*f i = (∑ i ∈ A, μ i)*z := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i hi => by rw [hz i (ha hi)]
        rw [aux P Finset.subset_union_left, aux C Finset.subset_union_right, hP, hC]
        ring
      rw [formula,formula,hsf]
      constructor <;> ring
