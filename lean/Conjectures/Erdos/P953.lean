import Mathlib

section
private abbrev proofMeshRootFrozenContract : Prop :=
  (
    (
    letI := Classical.propDecidable;
    ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      ∃ A : Set (ℝ × ℝ), MeasurableSet A ∧
        (∀ x ∈ A, Real.sqrt (x.1 ^ 2 + x.2 ^ 2) < r) ∧
        (∀ a ∈ A, ∀ b ∈ A, a ≠ b →
          ¬ ∃ m : ℤ, (m : ℝ) = Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)) ∧
        c * Real.sqrt r ≤ (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).real A
    )
  )
end

section
namespace ProofMesh.Node_p953_rat_const_and_nat_threshold
theorem goal : (∀ (P : ℝ → ℝ → Prop), (∃ q : ℚ, (0 : ℚ) < q ∧ ∃ R₀ : ℕ, 1 ≤ R₀ ∧ P (q : ℝ) (R₀ : ℝ)) → (∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℝ, 1 ≤ r₀ ∧ P c r₀)) :=
  by
    intro P h
    rcases h with ⟨q, hq, R, hR, hP⟩
    refine ⟨(q : ℝ), ?_, (R : ℝ), ?_, hP⟩
    · exact_mod_cast hq
    · exact_mod_cast hR

end ProofMesh.Node_p953_rat_const_and_nat_threshold
end

section
namespace ProofMesh.Node_p953_integer_avoiding_box_thickening
theorem goal : (
  let D (a b : ℝ × ℝ) := Real.sqrt ((a.1 - b.1)^2 + (a.2 - b.2)^2)
  ∀ (r δ : ℝ) (P : Finset (ℝ × ℝ)), 0 < δ → δ ≤ 1/4 → (∀ p ∈ P, D p (0,0) < r - δ) → (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ m : ℤ, δ ≤ |D p q - (m : ℝ)|) →
    ∃ A : Set (ℝ × ℝ), MeasurableSet A ∧ (∀ x ∈ A, D x (0,0) < r) ∧ (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ ∃ m : ℤ, (m : ℝ) = D a b) ∧ (P.card : ℝ) * δ^2 / 16 ≤ (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).real A
) :=
  by
    classical
    intro D r δ P hδ hsmall hball hgap
    let u (x : ℝ × ℝ) : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 x
    have hD (x y : ℝ × ℝ) : D x y = dist (u x) (u y) := by
      rw [WithLp.prod_dist_eq_of_L2]
      change D x y = Real.sqrt (dist x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2)
      simp [D, Real.dist_eq, sq_abs]
    let B (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
      Set.Ioo (p.1 - δ/8) (p.1 + δ/8) ×ˢ Set.Ioo (p.2 - δ/8) (p.2 + δ/8)
    have hB (p : ℝ × ℝ) : MeasurableSet (B p) := measurableSet_Ioo.prod measurableSet_Ioo
    have hclose {x p : ℝ × ℝ} (hx : x ∈ B p) : dist (u x) (u p) < δ/4 := by
      rcases hx with ⟨⟨hx₁, hx₂⟩, ⟨hx₃, hx₄⟩⟩
      have h1 : |x.1 - p.1| < δ/8 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have h2 : |x.2 - p.2| < δ/8 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hs : Real.sqrt ((x.1-p.1)^2 + (x.2-p.2)^2) ≤
          |x.1-p.1| + |x.2-p.2| := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        nlinarith [sq_abs (x.1-p.1), sq_abs (x.2-p.2),
          mul_nonneg (abs_nonneg (x.1-p.1)) (abs_nonneg (x.2-p.2))]
      rw [← hD]
      change Real.sqrt ((x.1-p.1)^2 + (x.2-p.2)^2) < δ/4
      linarith
    have hpert {x y p q : ℝ × ℝ} (hx : x ∈ B p) (hy : y ∈ B q) :
        |D x y - D p q| < δ/2 := by
      rw [hD, hD]
      have h1 := dist_triangle4 (u x) (u p) (u q) (u y)
      have h2 := dist_triangle4 (u p) (u x) (u y) (u q)
      rw [dist_comm (u q) (u y)] at h1
      rw [dist_comm (u p) (u x)] at h2
      exact abs_lt.mpr ⟨by linarith [hclose hx, hclose hy], by linarith [hclose hx, hclose hy]⟩
    have hdis : (P : Set (ℝ × ℝ)).PairwiseDisjoint B := by
      intro p hp q hq hpq
      refine Set.disjoint_left.mpr (fun x hx hy => ?_)
      have hg := hgap p hp q hq hpq 0
      have hl := hpert hx hy
      rw [hD x x, dist_self, zero_sub, abs_neg] at hl
      norm_num at hg
      linarith
    let μ : MeasureTheory.Measure (ℝ × ℝ) := MeasureTheory.volume
    have hvol (p : ℝ × ℝ) : μ (B p) = ENNReal.ofReal (δ/4) ^ 2 := by
      change MeasureTheory.volume (B p) = _
      rw [MeasureTheory.Measure.volume_eq_prod]
      unfold B
      rw [MeasureTheory.Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      rw [show p.1 + δ/8 - (p.1 - δ/8) = δ/4 by ring,
        show p.2 + δ/8 - (p.2 - δ/8) = δ/4 by ring, pow_two]
    have hfin (p : ℝ × ℝ) : μ (B p) ≠ ⊤ := by
      rw [hvol]
      finiteness
    refine ⟨⋃ p ∈ P, B p, P.measurableSet_biUnion (fun p _ => hB p), ?_, ?_, ?_⟩
    · intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨p, hp, hx⟩ := hx
      have ht := dist_triangle (u x) (u p) (u (0,0))
      rw [← hD p (0,0), ← hD x (0,0)] at ht
      linarith [hball p hp, hclose hx]
    · intro x hx y hy hxy hm
      simp only [Set.mem_iUnion] at hx hy
      obtain ⟨p, hp, hx⟩ := hx
      obtain ⟨q, hq, hy⟩ := hy
      obtain ⟨m, hm⟩ := hm
      by_cases hpq : p = q
      · subst q
        have hpos : 0 < D x y := by
          rw [hD]
          exact dist_pos.mpr (fun h => hxy ((WithLp.toLp_injective 2) h))
        have hlt : D x y < 1 := by
          rw [hD]
          have ht := dist_triangle (u x) (u p) (u y)
          rw [dist_comm (u p) (u y)] at ht
          linarith [hclose hx, hclose hy]
        have hmpos : 0 < m := by exact_mod_cast (hm.symm ▸ hpos)
        have hmlt : m < 1 := by exact_mod_cast (hm.symm ▸ hlt)
        omega
      · have hh := hpert hx hy
        rw [← hm, abs_sub_comm] at hh
        linarith [hgap p hp q hq hpq m]
    · change _ ≤ μ.real _
      rw [MeasureTheory.measureReal_biUnion_finset hdis (fun p _ => hB p) (fun p _ => hfin p)]
      have hv (p : ℝ × ℝ) : μ.real (B p) = (δ/4)^2 := by
        rw [MeasureTheory.measureReal_def, hvol, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
      simp_rw [hv, Finset.sum_const, nsmul_eq_mul]
      nlinarith

end ProofMesh.Node_p953_integer_avoiding_box_thickening
end

section
namespace ProofMesh.Node_m4leaf_pos_77032434
theorem goal : 0 < (1 : ℝ) :=
  by
    norm_num

end ProofMesh.Node_m4leaf_pos_77032434
end

section
namespace ProofMesh.Node_p953_lattice_density
private abbrev proofMeshFrozenType : Prop :=
  (
    let sq := fun (x y : ℤ × ℤ) => (x.1-y.1)^2 + (x.2-y.2)^2
    ∃ C T : ℕ, 1 ≤ C ∧ 1 ≤ T ∧ ∀ t : ℕ, T ≤ t →
      ∃ (d : ℕ) (A : Finset (ℤ × ℤ)), 4 ≤ d ∧ t*d^2 ≤ C*A.card ∧
        (∀ p ∈ A, sq p (0,0) ≤ ((d:ℤ)*t^2)^2) ∧
        (∀ p ∈ A, ∀ v ∈ A, p ≠ v → ∃ j : ℕ,
          ((d:ℤ)*j+1)^2 ≤ sq p v ∧ sq p v ≤ ((d:ℤ)*(j+1)-1)^2)
  )
section ProofMeshHelpers
namespace Sky
def B (k : ℕ) : ℕ := 2^k
def Dist (x y : ℤ × ℤ) := (x.1-y.1)^2 + (x.2-y.2)^2
def Safe (d : ℕ) (x y : ℤ × ℤ) := ∃ j : ℕ,
  ((d:ℤ)*j+1)^2 ≤ Dist x y ∧ Dist x y ≤ ((d:ℤ)*(j+1)-1)^2
def Pattern (b : ℕ) := ∃ z p : ℕ → ℤ,
  (∀ i < b^2, |z i| ≤ b ∧ 0 ≤ p i ∧ 8*p i ≤ 1000000000000*(b:ℤ)) ∧
  ∀ i j : ℕ, i < j → j < b^2 →
    (z j - z i)^2 ≤ 128*((j:ℤ)-i) ∧
    ((j:ℤ)-i)*(p i+1-p j) ≤ 10000000*(b:ℤ)*(z j-z i)^2
def Plan := ∀ k : ℕ, Pattern (B k)
def pt (b : ℕ) (z p : ℕ → ℤ) (i : ℕ × ℕ) : ℤ × ℤ :=
  (1024*(1000000000000*(b:ℤ))*i.1+p i.1, 1000000000000*(b:ℤ)*z i.1+i.2)
theorem near {d g w h y : ℤ}
    (hd : 8 ≤ d) (hg : 1 ≤ g) (hw : w^2 ≤ 128*g)
    (hu : 4*|y| ≤ d) (hh : 8*h ≤ d) (hf : -d ≤ 8*h) (hp : 100000*g*(1-h) ≤ d*w^2) :
    (d*(1024*g)+1)^2 ≤ (1024*d*g+h)^2+(d*w+y)^2 ∧
      (1024*d*g+h)^2+(d*w+y)^2 ≤ (d*(1024*g+1)-1)^2 := by
  have hd0 : 0 ≤ d := by omega
  have hg0 : 0 ≤ g := by omega
  have hs : 16*y^2 ≤ d^2 := by
    have he := pow_le_pow_left₀ (show 0 ≤ 4*|y| by positivity) hu 2
    rw [mul_pow,sq_abs] at he
    exact he
  have hm : d ≤ d*g := by nlinarith
  have hy : d^2*w^2 ≤ 4*(d*w+y)^2 := by
    by_cases e : w=0
    · subst w; nlinarith [sq_nonneg y]
    have h1 : 1 ≤ w^2 := by rcases lt_or_gt_of_ne e with h|h <;> nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg d),sq_nonneg (d*w+2*y)]
  constructor
  · by_cases h1 : h ≤ 1
    · have h2 := mul_le_mul_of_nonneg_left hp hd0
      have h3 := mul_nonneg (show 0 ≤ 1-h by omega) (show 0 ≤ d*g-1 by omega)
      nlinarith only [hy,h2,h3,sq_nonneg (1-h),sq_nonneg (d*w+y)]
    have h2 := pow_le_pow_left₀ (show 0 ≤ d*(1024*g)+1 by positivity)
      (show d*(1024*g)+1 ≤ 1024*d*g+h by linarith) 2
    linarith [sq_nonneg (d*w+y)]
  · have h1 : 0 ≤ 1024*d*g+h := by linarith
    have h2 := pow_le_pow_left₀ (show 0 ≤ 8*(1024*d*g+h) by positivity)
      (show 8*(1024*d*g+h) ≤ 8*(1024*d*g)+d by linarith) 2
    have h3 := mul_le_mul_of_nonneg_left hw (sq_nonneg d)
    have h4 := mul_le_mul_of_nonneg_left hm hd0
    have h5 := mul_nonneg (show 0 ≤ d-8 by omega) (show 0 ≤ d*g by positivity)
    nlinarith only [h2,h3,h4,h5,hs,sq_nonneg (d*w-y),sq_nonneg (d-1),sq_nonneg d]
theorem safe_comm {x y : ℤ × ℤ} {d : ℕ} (h : Safe d x y) : Safe d y x := by
  have he : Dist y x = Dist x y := by unfold Dist; ring
  unfold Safe
  rw [he]
  exact h
def box (b : ℕ) :=
  (Finset.range (b^2)) ×ˢ (Finset.range (250000000000*b))
theorem bounds {b : ℕ} {x : ℕ × ℕ} (h : x ∈ box b) :
    x.1 < b^2 ∧ (x.2:ℤ) < 250000000000*(b:ℤ) := by
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp h
  exact ⟨Finset.mem_range.mp h1, by exact_mod_cast Finset.mem_range.mp h2⟩
theorem separate {b : ℕ} (hb : 0 < b) {z p : ℕ → ℤ}
    (hu : ∀ i < b^2, |z i| ≤ b ∧ 0 ≤ p i ∧ 8*p i ≤ 1000000000000*(b:ℤ))
    (hs : ∀ i j : ℕ, i < j → j < b^2 →
      (z j-z i)^2 ≤ 128*((j:ℤ)-i) ∧
      ((j:ℤ)-i)*(p i+1-p j) ≤ 10000000*(b:ℤ)*(z j-z i)^2)
    {x y : ℕ × ℕ} (hx : x ∈ box b) (hy : y ∈ box b) (hn : x ≠ y) :
    Safe (1000000000000*b) (pt b z p x) (pt b z p y) := by
  have ordered : ∀ u ∈ box b, ∀ v ∈ box b, u.1 < v.1 →
      Safe (1000000000000*b) (pt b z p v) (pt b z p u) := by
    intro u hu' v hv' huv
    obtain ⟨hi,hx'⟩ := bounds hu'
    obtain ⟨hj,hy'⟩ := bounds hv'
    obtain ⟨_,h1,h2⟩ := hu _ hi
    obtain ⟨_,h3,h4⟩ := hu _ hj
    obtain ⟨hw,hp⟩ := hs _ _ huv hj
    have h := near (d:=1000000000000*(b:ℤ)) (g:=(v.1:ℤ)-u.1) (w:=z v.1-z u.1)
      (h:=p v.1-p u.1) (y:=(v.2:ℤ)-u.2)
      (by omega) (by omega) hw (by
        have e : |(v.2:ℤ)-u.2| ≤ 250000000000*(b:ℤ) := by rw [abs_le]; omega
        omega) (by omega) (by omega)
      (by linarith only [hp])
    refine ⟨1024*(v.1-u.1), ?_⟩
    simp only [Dist,pt]
    push_cast [huv.le]
    constructor <;> linarith only [h.1,h.2]
  rcases lt_trichotomy x.1 y.1 with h|h|h
  · exact safe_comm (ordered _ hx _ hy h)
  · obtain ⟨_,hx'⟩ := bounds hx
    obtain ⟨_,hy'⟩ := bounds hy
    have h0 : x.2 ≠ y.2 := fun e => hn (Prod.ext h e)
    have hl : 1 ≤ ((x.2:ℤ)-y.2)^2 := by
      rcases lt_or_gt_of_ne h0 with hl|hl
      · have : (x.2:ℤ)+1 ≤ y.2 := by omega
        nlinarith
      · have : (y.2:ℤ)+1 ≤ x.2 := by omega
        nlinarith
    have hh := pow_le_pow_left₀ (abs_nonneg ((x.2:ℤ)-y.2))
      (show |(x.2:ℤ)-y.2| ≤ 1000000000000*(b:ℤ)-1 by rw [abs_le]; omega) 2
    rw [sq_abs] at hh
    refine ⟨0, ?_⟩
    simp only [Dist,pt,h]
    push_cast
    constructor <;> linarith only [hl,hh]
  · exact ordered _ hy _ hx h
theorem inside {b t : ℕ} (hb : 0 < b) (ht : 64*b ≤ t) {z p : ℕ → ℤ}
    (hu : ∀ i < b^2, |z i| ≤ b ∧ 0 ≤ p i ∧ 8*p i ≤ 1000000000000*(b:ℤ))
    {x : ℕ × ℕ} (hx : x ∈ box b) :
    Dist (pt b z p x) (0,0) ≤ (((1000000000000*b:ℕ):ℤ)*t^2)^2 := by
  obtain ⟨hi,hx'⟩ := bounds hx
  obtain ⟨hz,hp,hp'⟩ := hu _ hi
  have h0 : (1:ℤ) ≤ b := by omega
  have h1 : (x.1:ℤ) < (b:ℤ)^2 := by exact_mod_cast hi
  have h2 : 64*(b:ℤ) ≤ t := by omega
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  let X := (pt b z p x).1
  let Y := (pt b z p x).2
  have hl : |X|+|Y| ≤ 1000000000000*(b:ℤ)*t^2 := by
    have hm := mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg b)
    have hn := mul_le_mul_of_nonneg_left h1.le (Int.natCast_nonneg b)
    have hs := mul_le_mul_of_nonneg_left (abs_le.mp hz).1 (Int.natCast_nonneg b)
    have hr := mul_le_mul_of_nonneg_left (abs_le.mp hz).2 (Int.natCast_nonneg b)
    have hw := mul_le_mul_of_nonneg_left h0 (sq_nonneg (b:ℤ))
    have hv := mul_le_mul_of_nonneg_left h0 (Int.natCast_nonneg b)
    have hx0 : 0 ≤ X := by simp only [X,pt]; positivity
    rw [abs_of_nonneg hx0,←le_sub_iff_add_le',abs_le]
    simp only [X,Y,pt]
    constructor <;> linarith
  have h := pow_le_pow_left₀ (by positivity) hl 2
  have hc := mul_nonneg (abs_nonneg X) (abs_nonneg Y)
  change (X-0)^2+(Y-0)^2 ≤ _
  push_cast
  nlinarith only [h,hc,sq_abs X,sq_abs Y]
def Energy (b : ℕ) (z : ℕ → ℤ) : Prop :=
  ∀ (H w : ℕ → ℝ), Monotone w →
    (∀ i, H (i+1) ≤ H i + 1) →
    (∀ i j : ℕ, i < j → H i < H (i+1) → H j < H (j+1) →
      ((z j:ℝ)-z i)^2 ≤ ((j:ℝ)-i)*(w j-w i)) →
    H (b^2) - H 0 ≤ 17*(b:ℝ) + 1000000*b*(w (b^2)-w 0)
def Pay : Prop := ∀ (b : ℕ) (z : ℕ → ℤ), 0 < b → Energy b z →
  ∃ p : ℕ → ℤ, (∀ i < b^2, 0 ≤ p i ∧ 8*p i ≤ 1000000000000*(b:ℤ)) ∧
    ∀ i j : ℕ, i < j → j < b^2 →
      ((j:ℤ)-i)*(p i+1-p j) ≤ 10000000*(b:ℤ)*(z j-z i)^2
theorem join_cost {a b r s u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : r^2 ≤ a*u) (hs : s^2 ≤ b*v) : (r+s)^2 ≤ (a+b)*(u+v) := by
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  nlinarith only [sq_nonneg (b*r-a*s),
    mul_le_mul_of_nonneg_left hr (show 0 ≤ b*(a+b) by positivity),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ a*(a+b) by positivity)]

def scores (b : ℕ) (z : ℕ → ℤ) (i : ℕ) : Set ℝ :=
  {r | ∃ H w : ℕ → ℝ, Monotone w ∧
    (∀ n, H (n+1) ≤ H n + 1) ∧
    (∀ x y : ℕ, x < y → H x < H (x+1) → H y < H (y+1) →
      ((z y:ℝ)-z x)^2 ≤ ((y:ℝ)-x)*(w y-w x)) ∧
    H i < H (i+1) ∧ (∀ n, i < n → H n = H (i+1) ∧ w n = w i) ∧
    r = H (i+1)-H 0-1000000*(b:ℝ)*(w i-w 0)}

theorem unit_score (b : ℕ) (z : ℕ → ℤ) (i : ℕ) : 1 ∈ scores b z i := by
  refine ⟨fun n => if i < n then 1 else 0,fun _ => 0,monotone_const,?_,?_,?_,?_,?_⟩
  · intro n
    dsimp only
    split_ifs <;> norm_num
  · intro x y hxy hx hy
    by_cases h : i < x+1
    · simp [show i < y by omega,show i < y+1 by omega] at hy
    simp [h,show ¬ i < x by omega] at hx
  · simp
  · intro n hn
    simp [hn]
  simp

theorem score_cap {b : ℕ} {z : ℕ → ℤ} (he : Energy b z) {i : ℕ} (hi : i < b^2)
    {r : ℝ} (h : r ∈ scores b z i) : r ≤ 17*(b:ℝ) := by
  obtain ⟨H,w,hw,hH,hg,_,ht,rfl⟩ := h
  have hb := he H w hw hH hg
  rw [(ht _ hi).1,(ht _ hi).2] at hb
  linarith

theorem score_bdd {b : ℕ} {z : ℕ → ℤ} (he : Energy b z) {i : ℕ} (hi : i < b^2) :
    BddAbove (scores b z i) := ⟨17*(b:ℝ),fun _ h => score_cap he hi h⟩

noncomputable def stepCost (z : ℕ → ℤ) (i j : ℕ) : ℝ :=
  ((z j:ℝ)-z i)^2 / ((j:ℝ)-i)

theorem step_spec {z : ℕ → ℤ} {i j : ℕ} (hij : i < j) :
    0 ≤ stepCost z i j ∧ ((j:ℝ)-i) * stepCost z i j = ((z j:ℝ)-z i)^2 := by
  have hj : 0 < (j:ℝ)-i := sub_pos.mpr (by exact_mod_cast hij)
  unfold stepCost
  exact ⟨by positivity,mul_div_cancel₀ _ hj.ne'⟩
theorem append_score {b i j : ℕ} {z : ℕ → ℤ} (hij : i < j)
    {r : ℝ} (hr : r ∈ scores b z i) :
    r + 1 - 1000000*(b:ℝ)*stepCost z i j ∈ scores b z j := by
  obtain ⟨H,w,hw,hH,hg,hI,ht,rfl⟩ := hr
  obtain ⟨hn,he⟩ := step_spec (z:=z) hij
  let G (n : ℕ) := if n ≤ j then H n else H (i+1)+1
  let W (n : ℕ) := if n < j then w n else w i + stepCost z i j
  have ge (x : ℕ) : w x ≤ w i := by
    rcases le_or_gt x i with h|h
    · exact hw h
    exact (ht x h).2.le
  have act {x : ℕ} (hx : G x < G (x+1)) :
      x = j ∨ (x ≤ i ∧ H x < H (x+1)) := by
    by_cases xj : x = j
    · exact Or.inl xj
    right
    have hxj : x < j := by
      by_contra! h
      simp [G,show ¬ x ≤ j by omega,show ¬ x+1 ≤ j by omega] at hx
    simp only [G,ite_eq_left hxj.le,ite_eq_left (show x+1 ≤ j by omega)] at hx
    refine ⟨?_,hx⟩
    by_contra! hi
    rw [(ht x hi).1,(ht (x+1) (by omega)).1] at hx
    exact lt_irrefl _ hx
  refine ⟨G,W,?_,?_,?_,?_,?_,?_⟩
  · intro x y hxy
    unfold W
    split_ifs with h k
    · exact hw hxy
    · exact le_trans (ge x) (le_add_of_nonneg_right hn)
    · omega
    exact le_rfl
  · intro x
    rcases lt_trichotomy x j with h|rfl|h
    · simpa only [G,ite_eq_left h.le,ite_eq_left (show x+1 ≤ j by omega)] using hH x
    · simp [G,(ht _ hij).1]
    simp [G,show ¬ x+1 ≤ j by omega,show ¬ x ≤ j by omega]
  · intro x y hxy hx hy
    rcases act hx with rfl | ⟨hx',hx''⟩
    · have := act hy
      omega
    rw [show W x = w x by exact ite_eq_left (by omega)]
    rcases act hy with rfl | ⟨hy',hy''⟩
    · rw [show W y = w i + stepCost z i y by exact ite_eq_right (by omega)]
      rcases eq_or_lt_of_le hx' with rfl | hxi
      · rw [add_sub_cancel_left,he]
      have h1 := hg x i hxi hx'' hI
      have ht' := join_cost (sub_pos.mpr (show (x:ℝ) < i by exact_mod_cast hxi))
        (sub_pos.mpr (show (i:ℝ) < y by exact_mod_cast hij)) h1 he.ge
      convert ht' using 1 <;> ring
    rw [show W y = w y by exact ite_eq_left (by omega)]
    exact hg x y hxy hx'' hy''
  · simp [G,(ht j hij).1]
  · intro n hjn
    simp [G,W,show ¬ n ≤ j by omega,show ¬ n < j by omega]
  · simp only [G,W,ite_eq_right (show ¬ j+1 ≤ j by omega),ite_eq_left (Nat.zero_le j),
      ite_eq_right (lt_irrefl j),ite_eq_left (show 0 < j by omega)]
    ring
theorem pay : Pay := by
  intro b z _ he
  let R (i : ℕ) : ℝ := sSup (scores b z i)
  let p (i : ℕ) : ℤ := ⌊2*R i⌋
  have ne (i : ℕ) : (scores b z i).Nonempty := ⟨1,unit_score b z i⟩
  have upper (i : ℕ) : (p i:ℝ) ≤ 2*R i := Int.floor_le _
  have lower (i : ℕ) : 2*R i < (p i:ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨p,?_,?_⟩
  · intro i hi
    have lo : 1 ≤ R i := le_csSup (score_bdd he hi) (unit_score b z i)
    have up : R i ≤ 17*(b:ℝ) := csSup_le (ne i) (fun _ hr => score_cap he hi hr)
    have h0 : (0:ℝ) ≤ p i := by linarith [lower i]
    have h1 : 8*(p i:ℝ) ≤ 1000000000000*(b:ℝ) := by linarith [upper i]
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  intro i j hij hj
  have r : R i ≤ R j-1+1000000*(b:ℝ)*stepCost z i j := by
    apply csSup_le (ne i)
    intro s hs
    have hu : s + 1 - 1000000*(b:ℝ)*stepCost z i j ≤ R j :=
      le_csSup (score_bdd he hj) (append_score hij hs)
    linarith
  have d : (p i:ℝ)+1-p j ≤ 2000000*(b:ℝ)*stepCost z i j := by
    linarith [upper i,lower j]
  have g : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast hij.le)
  have f : ((j:ℝ)-i)*((p i:ℝ)+1-p j) ≤ 10000000*(b:ℝ)*((z j:ℝ)-z i)^2 := by
    calc
      _ ≤ ((j:ℝ)-i)*(2000000*(b:ℝ)*stepCost z i j) := mul_le_mul_of_nonneg_left d g
      _ = 2000000*(b:ℝ)*(((j:ℝ)-i)*stepCost z i j) := by ring
      _ ≤ _ := by
        rw [(step_spec (z:=z) hij).2]
        exact mul_le_mul_of_nonneg_right (by gcongr; norm_num) (sq_nonneg _)
  exact_mod_cast f
theorem bp (k : ℕ) : 0 < B k := pow_pos (by decide) _
theorem bs (k : ℕ) : B (k+1) = 2*B k := by unfold B; rw [pow_succ,mul_comm]
theorem bsq (k : ℕ) : (B (k+1))^2 = 4*(B k)^2 := by rw [bs]; ring
def curve : ℕ → ℕ → ℤ
  | 0, _ => 0
  | k+1, i =>
    let n := (B k)^2
    if i < n then curve k i - B k
    else if i < 2*n then curve k (i-n)
    else if i < 3*n then curve k (i-2*n) + B k
    else -curve k (i-3*n)
theorem qzero {k i : ℕ} (h : i < (B k)^2) : curve (k+1) i = curve k i - B k := by
  rw [curve]; simp only [ite_eq_left h]
theorem qone {k i : ℕ} (h : i < (B k)^2) :
    curve (k+1) ((B k)^2+i) = curve k i := by
  rw [curve]
  simp only [ite_eq_right (show ¬(B k)^2+i < (B k)^2 by omega),
    ite_eq_left (show (B k)^2+i < 2*(B k)^2 by omega),Nat.add_sub_cancel_left]
theorem qtwo {k i : ℕ} (h : i < (B k)^2) :
    curve (k+1) (2*(B k)^2+i) = curve k i + B k := by
  rw [curve]
  simp only [ite_eq_right (show ¬2*(B k)^2+i < (B k)^2 by omega),
    ite_eq_right (show ¬2*(B k)^2+i < 2*(B k)^2 by omega),
    ite_eq_left (show 2*(B k)^2+i < 3*(B k)^2 by omega),Nat.add_sub_cancel_left]
theorem qthree {k i : ℕ} (_h : i < (B k)^2) :
    curve (k+1) (3*(B k)^2+i) = -curve k i := by
  rw [curve]
  simp only [ite_eq_right (show ¬3*(B k)^2+i < (B k)^2 by omega),
    ite_eq_right (show ¬3*(B k)^2+i < 2*(B k)^2 by omega),
    ite_eq_right (show ¬3*(B k)^2+i < 3*(B k)^2 by omega),Nat.add_sub_cancel_left]
theorem quarter {i n : ℕ} (hi : i < 4*n) :
    ∃ a < n, i=a ∨ i=n+a ∨ i=2*n+a ∨ i=3*n+a := by
  by_cases h : i < n
  · exact ⟨i,h,Or.inl rfl⟩
  by_cases h' : i < 2*n
  · exact ⟨i-n,by omega,by omega⟩
  by_cases h'' : i < 3*n
  · exact ⟨i-2*n,by omega,by omega⟩
  exact ⟨i-3*n,by omega,by omega⟩
theorem mild {x b : ℤ} (h : |x| < 2*b) :
    (x + (2*b-1))^2 ≤ 16*b^2 ∧ x^2 ≤ 16*b^2 := by
  have he := abs_lt.mp h
  have h0 : 0 ≤ x+(2*b-1) := by omega
  have hh : x+(2*b-1) ≤ 4*b := by omega
  have hr : |x| ≤ 4*b := by omega
  constructor
  · nlinarith only [pow_le_pow_left₀ h0 hh 2]
  · have hs := pow_le_pow_left₀ (abs_nonneg x) hr 2
    rw [sq_abs] at hs
    nlinarith only [hs]
theorem edges {k i : ℕ} (hi : i < (B k)^2) :
    |curve k i| < B k ∧
    (curve k i+((B k:ℤ)-1))^2 ≤ 16*(i:ℤ) ∧
    (curve k i)^2 ≤ 16*((B k:ℤ)^2-1-i) := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by simpa [B] using hi
    rw [this]; norm_num [curve,B]
  | succ k ih =>
    rw [bsq] at hi
    obtain ⟨j,hj,e⟩ := quarter hi
    obtain ⟨hx,hl,hr⟩ := ih hj
    have ha := abs_lt.mp hx
    have hu : (j:ℤ)+1 ≤ (B k:ℤ)^2 := by exact_mod_cast hj
    have hh := bp k
    rw [bs]
    push_cast
    have h0 : |curve k j-B k| < 2*(B k:ℤ) := by rw [abs_lt]; omega
    have h1 : |curve k j| < 2*(B k:ℤ) := by omega
    have h2 : |curve k j+B k| < 2*(B k:ℤ) := by rw [abs_lt]; omega
    have h3 : |-curve k j| < 2*(B k:ℤ) := by rw [abs_neg]; exact h1
    rcases e with rfl|rfl|rfl|rfl
    · rw [qzero hj]
      exact ⟨h0,by linarith only [hl],by linarith only [(mild h0).2,hu,sq_nonneg (B k:ℤ)]⟩
    · rw [qone hj]; push_cast
      exact ⟨h1,by linarith only [(mild h1).1,Int.natCast_nonneg j],
        by linarith only [(mild h1).2,hu,sq_nonneg (B k:ℤ)]⟩
    · rw [qtwo hj]; push_cast
      exact ⟨h2,by linarith only [(mild h2).1,Int.natCast_nonneg j,sq_nonneg (B k:ℤ)],
        by linarith only [(mild h2).2,hu]⟩
    · rw [qthree hj]; push_cast
      exact ⟨h3,by linarith only [(mild h3).1,Int.natCast_nonneg j,sq_nonneg (B k:ℤ)],
        by linarith only [hr]⟩
theorem cross {n i j x y : ℤ}
    (hx : x^2 ≤ 16*(n-1-i)) (hy : y^2 ≤ 16*j) :
    (y+1-x)^2 ≤ 128*(n+j-i) ∧ (-y-1-x)^2 ≤ 128*(n+j-i) := by
  constructor
  · nlinarith only [hx,hy,sq_nonneg (x+y),sq_nonneg (x+1),sq_nonneg (y-1),
      sq_nonneg x,sq_nonneg y]
  · nlinarith only [hx,hy,sq_nonneg (x-y),sq_nonneg (x-1),sq_nonneg (y-1),
      sq_nonneg x,sq_nonneg y]
theorem gentle {k i j : ℕ} (hi : i < j) (hj : j < (B k)^2) :
    (curve k j-curve k i)^2 ≤ 128*((j:ℤ)-i) := by
  induction k generalizing i j with
  | zero => simp only [B,pow_zero,one_pow] at hj; omega
  | succ k ih =>
    have hx := (edges (hi.trans hj)).1
    have hy := (edges hj).1
    rw [bs] at hx hy
    push_cast at hx hy
    have far : (B k)^2 ≤ j-i → (curve (k+1) j-curve (k+1) i)^2 ≤ 128*((j:ℤ)-i) := by
      intro h
      have h0 : (B k:ℤ)^2 ≤ ((j-i:ℕ):ℤ) := by exact_mod_cast h
      rw [Int.natCast_sub hi.le] at h0
      nlinarith only [h0,(mild hx).2,(mild hy).2,
        sq_nonneg (curve (k+1) j+curve (k+1) i),sq_nonneg (B k:ℤ)]
    rw [bsq] at hj
    obtain ⟨u,hu,eu⟩ := quarter (hi.trans hj)
    obtain ⟨v,hv,ev⟩ := quarter hj
    have hc := cross (edges hu).2.2 (edges hv).2.1
    rcases eu with e|e|e|e <;> rcases ev with f|f|f|f <;> subst i <;> subst j <;>
      try (exfalso; clear far hx hy hc; omega)
    · rw [qzero hu,qzero hv]; linarith only [ih (by omega : u < v) hv]
    · rw [qzero hu,qone hv]; push_cast; linarith only [hc.1]
    · exact far (by omega)
    · exact far (by omega)
    · rw [qone hu,qone hv]; push_cast; linarith only [ih (by omega : u < v) hv]
    · rw [qone hu,qtwo hv]; push_cast; linarith only [hc.1]
    · exact far (by omega)
    · rw [qtwo hu,qtwo hv]; push_cast; linarith only [ih (by omega : u < v) hv]
    · rw [qtwo hu,qthree hv]; push_cast; linarith only [hc.2]
    · rw [qthree hu,qthree hv]; push_cast; linarith only [ih (by omega : u < v) hv]
def Block (k : ℕ) (z : ℕ → ℤ) (s : ℕ) (c e : ℝ) : Prop :=
  (e=1 ∨ e= -1) ∧ ∀ i < (B k)^2, (z (s+i):ℝ) = c + e*(curve k i:ℝ)
theorem sub_blocks {k s : ℕ} {z : ℕ → ℤ} {c e : ℝ} (h : Block (k+1) z s c e) :
    Block k z s (c-e*B k) e ∧ Block k z (s+(B k)^2) c e ∧
    Block k z (s+2*(B k)^2) (c+e*B k) e ∧ Block k z (s+3*(B k)^2) c (-e) := by
  obtain ⟨he,ha⟩ := h
  rw [bsq] at ha
  have hn : -e=1 ∨ -e= -1 := by rcases he with rfl|rfl <;> norm_num
  refine ⟨⟨he,?_⟩,⟨he,?_⟩,⟨he,?_⟩,⟨hn,?_⟩⟩
  · intro j hj
    rw [ha j (by omega),qzero hj]
    push_cast
    ring
  · intro j hj
    rw [add_assoc,ha _ (by omega),qone hj]
  · intro j hj
    rw [add_assoc,ha _ (by omega),qtwo hj]
    push_cast
    ring
  · intro j hj
    rw [add_assoc,ha _ (by omega),qthree hj]
    push_cast
    ring
theorem block_range {k s : ℕ} {z : ℕ → ℤ} {c e : ℝ}
    (h : Block k z s c e) {i : ℕ} (hi : s ≤ i) (hi' : i < s+(B k)^2) :
    |(z i:ℝ)-c| ≤ B k := by
  have hj : i-s < (B k)^2 := by omega
  have hv : |(curve k (i-s):ℝ)| ≤ B k := by exact_mod_cast (edges hj).1.le
  have he := h.2 _ hj
  rw [Nat.add_sub_of_le hi] at he
  rw [he,add_sub_cancel_left,abs_mul,show |e|=1 by rcases h.1 with rfl|rfl <;> norm_num,one_mul]
  exact hv
def Mark (H : ℕ → ℝ) (s n i : ℕ) := s ≤ i ∧ i < s+n ∧ H i < H (i+1)
theorem marked {H : ℕ → ℝ} {s n : ℕ} (h : H s < H (s+n)) : ∃ i, Mark H s n i := by
  induction n with
  | zero => exact (lt_irrefl _ h).elim
  | succ n ih =>
    by_cases hn : H s < H (s+n)
    · obtain ⟨i,hl,hu,hi⟩ := ih hn
      exact ⟨i,hl,by omega,hi⟩
    exact ⟨s+n,by omega,by omega,lt_of_le_of_lt (le_of_not_gt hn) h⟩
def Charged (z : ℕ → ℤ) (H w : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i < j → H i < H (i+1) → H j < H (j+1) →
    ((z j:ℝ)-z i)^2 ≤ ((j:ℝ)-i)*(w j-w i)
theorem osc {z : ℕ → ℤ} {H w : ℕ → ℝ} (hw : Monotone w) (ht : Charged z H w)
    {s n i j : ℕ} (hi : Mark H s n i) (hj : Mark H s n j) :
    ((z j:ℝ)-z i)^2 ≤ (n:ℝ)*(w (s+n)-w s) := by
  have pos : ∀ a b : ℕ, a < b → Mark H s n a → Mark H s n b →
      ((z b:ℝ)-z a)^2 ≤ (n:ℝ)*(w (s+n)-w s) := by
    rintro a b hab ⟨ha,_,ha'⟩ ⟨_,hb,hb'⟩
    have hh : (b:ℝ)-a ≤ (n:ℝ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : b ≤ n+a)
    exact (ht a b hab ha' hb').trans
      (mul_le_mul hh (sub_le_sub (hw hb.le) (hw ha)) (sub_nonneg.mpr (hw hab.le)) (by positivity))
  rcases lt_trichotomy i j with h|rfl|h
  · exact pos _ _ h hi hj
  · rw [sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hw (by omega)))
  linarith only [pos _ _ h hj hi]
def tent (b h : ℝ) := max 0 (b-|h|)
def model (b r h : ℝ) := r*tent b h + 1000000*(16*b^2-h^2)
theorem shift953 {b r h u E : ℝ} (hb : 0 < b) (hr : 1000000*b ≤ r)
    (hh : |h| ≤ b) (hu : |u| ≤ 3*b) (_he : 0 ≤ E) (hd : (h-u)^2 ≤ 4*b^2*E) :
    model b r h ≤ model b r u + 100000*b^2 + (r^2/1000)*E := by
  let d := |h-u|
  have hd0 : 0 ≤ d := abs_nonneg _
  have h₂ : d^2 ≤ 4*b^2*E := by simpa [d,sq_abs] using hd
  have hr' : 0 ≤ r := by linarith
  have ht : tent b h ≤ tent b u+d := by
    have h₀ : |u| ≤ d + |h| := by
      simpa [d, abs_sub_comm h u] using (abs_sub_le u h 0)
    unfold tent
    exact max_le (by linarith [le_max_left (0:ℝ) (b-|u|)])
      (by linarith [le_max_right (0:ℝ) (b-|u|)])
  have hp : u^2-h^2 ≤ 4*b*d := by
    have hx : |u+h| ≤ 4*b := le_trans (abs_add_le _ _) (by linarith)
    calc
      _ ≤ |(u+h)*(h-u)| := by
        rw [show (u+h)*(h-u) = -(u^2-h^2) by ring,abs_neg]
        exact le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx hd0
  have hlast : 5*r*d ≤ 100000*b^2 + (r^2/1000)*E := by
    apply le_of_mul_le_mul_left _ (show 0 < b^2 by positivity)
    nlinarith only [sq_nonneg (r*d-10000*b^2),mul_le_mul_of_nonneg_left h₂ (sq_nonneg r),
      sq_nonneg (b^2)]
  unfold model
  nlinarith only [mul_le_mul_of_nonneg_left ht hr',hp,mul_le_mul_of_nonneg_right hr hd0,hlast]
theorem tents953 {b h : ℝ} (_hb : 0 ≤ b) (hh : |h| ≤ 2*b) :
    tent b (h+b) + tent b h + tent b (h-b) + tent b h = tent (2*b) h := by
  rw [abs_le] at hh
  unfold tent
  rcases le_or_gt h (-b) with h₀|h₀
  · rw [abs_of_nonpos (show h+b ≤ 0 by linarith),abs_of_nonpos (show h ≤ 0 by linarith),
      abs_of_nonpos (show h-b ≤ 0 by linarith)]
    rw [max_eq_right (by linarith),max_eq_left (by linarith),max_eq_left (by linarith),
      max_eq_right (by linarith)]
    ring
  rcases le_or_gt h 0 with h₁|h₁
  · rw [abs_of_nonneg (show 0 ≤ h+b by linarith),abs_of_nonpos h₁,
      abs_of_nonpos (show h-b ≤ 0 by linarith)]
    rw [max_eq_right (by linarith),max_eq_right (by linarith),max_eq_left (by linarith),
      max_eq_right (by linarith)]
    ring
  rw [abs_of_nonneg (show 0 ≤ h+b by linarith),abs_of_nonneg h₁.le]
  rcases le_or_gt h b with h₂|h₂
  · rw [abs_of_nonpos (show h-b ≤ 0 by linarith),max_eq_left (by linarith),
      max_eq_right (by linarith),max_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  rw [abs_of_nonneg (show 0 ≤ h-b by linarith),max_eq_left (by linarith),
    max_eq_left (by linarith),max_eq_right (by linarith),max_eq_right (by linarith)]
  ring
theorem model_pos {b r u : ℝ} (hb : 0 < b) (hr : 1000000*b ≤ r) (hu : |u| ≤ 3*b) :
    0 ≤ model b r u := by
  have hp := pow_le_pow_left₀ (abs_nonneg u) hu 2
  rw [sq_abs] at hp
  exact add_nonneg (mul_nonneg (by linarith : 0 ≤ r) (le_max_left _ _))
    (mul_nonneg (by norm_num) (by nlinarith))
theorem collect {b h r R E X e : ℝ} (hb : 0 ≤ b) (hh : |h| ≤ 2*b)
    (he : e=1 ∨ e= -1) (hE : 0 ≤ E) (hR : R = 63*r/64)
    (hk : R*X ≤ model b R (h+e*b) + model b R h + model b R (h-e*b) + model b R h
      + 4*(100000*b^2+(R^2/1000)*E) + R^2*E) :
    r*X ≤ model (2*b) r h + r^2*E := by
  have ht : tent b (h+e*b)+tent b h+tent b (h-e*b)+tent b h = tent (2*b) h := by
    rcases he with rfl|rfl
    · simpa only [one_mul] using tents953 hb hh
    rw [neg_one_mul,sub_neg_eq_add,←sub_eq_add_neg]
    linarith only [tents953 hb hh]
  subst R
  unfold model at hk ⊢
  have hm := congrArg (fun x => r*x) ht
  rcases he with rfl|rfl <;>
    linarith only [hk,hm,sq_nonneg h,sq_nonneg b,mul_nonneg (sq_nonneg r) hE]
def Est (k : ℕ) (z : ℕ → ℤ) (H w : ℕ → ℝ) : Prop :=
  ∀ {s : ℕ} {c e r : ℝ}, Block k z s c e → 1000000*(B k:ℝ) ≤ r →
    ∀ {i : ℕ}, Mark H s ((B k)^2) i →
      r*(H (s+(B k)^2)-H s) ≤ model (B k) r ((z i:ℝ)-c) + r^2*(w (s+(B k)^2)-w s)
theorem local_est {k s : ℕ} {z : ℕ → ℤ} {H w : ℕ → ℝ} {c e r h E : ℝ}
    (hw : Monotone w) (ih : Est k z H w) (hb : Block k z s c e) (hr : 1000000*(B k:ℝ) ≤ r)
    (he : 0 ≤ E) (hu : |h-c| ≤ 3*(B k:ℝ))
    (hd : ∀ j, Mark H s ((B k)^2) j → ((z j:ℝ)-h)^2 ≤ 4*(B k:ℝ)^2*E) :
    r*(H (s+(B k)^2)-H s) ≤ model (B k) r (h-c) +
      (100000*(B k:ℝ)^2+(r^2/1000)*E) + r^2*(w (s+(B k)^2)-w s) := by
  have hbp : (0:ℝ) < B k := by exact_mod_cast bp k
  by_cases hh : H s < H (s+(B k)^2)
  · obtain ⟨j,hj⟩ := marked hh
    have hh' := block_range hb hj.1 hj.2.1
    have hd' : ((z j:ℝ)-c-(h-c))^2 ≤ 4*(B k:ℝ)^2*E := by linarith only [hd j hj]
    have ht := shift953 hbp hr hh' hu he hd'
    linarith only [ht,ih hb hr hj]
  have hr0 : 0 ≤ r := by linarith
  have hk := mul_nonpos_of_nonneg_of_nonpos hr0 (sub_nonpos.mpr (le_of_not_gt hh))
  exact hk.trans (add_nonneg (add_nonneg (model_pos hbp hr hu) (by positivity))
    (mul_nonneg (sq_nonneg r) (sub_nonneg.mpr (hw (by omega)))))
theorem est0 {z : ℕ → ℤ} {H w : ℕ → ℝ} (hw : Monotone w)
    (hh : ∀ i, H (i+1) ≤ H i+1) : Est 0 z H w := by
  intro s c e r h hr i hm
  have hn : (B 0)^2 = 1 := rfl
  change 1000000*(↑(1:ℕ):ℝ) ≤ r at hr
  rw [Nat.cast_one] at hr
  rw [hn] at hm ⊢
  have hi : i=s := by unfold Mark at hm; omega
  have he := h.2 0 (by decide)
  simp only [curve,Int.cast_zero,mul_zero,add_zero] at he
  rw [hi,he,sub_self]
  have h1 := mul_le_mul_of_nonneg_left (hh s) (by linarith : 0 ≤ r)
  have h2 := mul_nonneg (sq_nonneg r) (sub_nonneg.mpr (hw (show s ≤ s+1 by omega)))
  norm_num [model,tent,B]
  linarith only [h1,h2]
theorem est_step {k : ℕ} {z : ℕ → ℤ} {H w : ℕ → ℝ} (hw : Monotone w)
    (ht : Charged z H w) (ih : Est k z H w) : Est (k+1) z H w := by
  intro s c e r hb hr i hi
  let n := (B k)^2
  let b : ℝ := B k
  let h : ℝ := z i
  let R := 63*r/64
  let E := w (s+4*n)-w s
  have hbp : 0 < b := by unfold b; exact_mod_cast bp k
  have hh := block_range hb hi.1 hi.2.1
  rw [bsq] at hi ⊢
  rw [bs] at hh hr ⊢
  push_cast at hh hr ⊢
  change |h-c| ≤ 2*b at hh
  have hr' : 1000000*b ≤ R := by unfold R b; linarith only [hr]
  have hE : 0 ≤ E := sub_nonneg.mpr (hw (by omega))
  have sub {a : ℕ} {u v : ℝ} (ha : s ≤ a) (ha' : a+n ≤ s+4*n)
      (h0 : Block k z a u v) (h1 : |h-u| ≤ 3*b) :
      R*(H (a+n)-H a) ≤ model b R (h-u) + (100000*b^2+(R^2/1000)*E)
        + R^2*(w (a+n)-w a) := by
    apply local_est hw ih h0 hr' hE h1
    intro j hj
    have hm : Mark H s (4*n) j := by
      change Mark H a n j at hj
      exact ⟨ha.trans hj.1,lt_of_lt_of_le hj.2.1 ha',hj.2.2⟩
    have hx := osc hw ht hi hm
    push_cast at hx
    exact hx
  obtain ⟨q0,q1,q2,q3⟩ := sub_blocks hb
  have hx : |h-(c-e*b)| ≤ 3*b ∧ |h-(c+e*b)| ≤ 3*b := by
    have hu := abs_le.mp hh
    rcases hb.1 with he|he <;> rw [he,abs_le,abs_le] <;> constructor <;> constructor <;> linarith
  have hu : |h-c| ≤ 3*b := by linarith
  have f0 := sub (le_refl s) (by omega) q0 hx.1
  have f1 := sub (a:=s+n) (by omega) (by omega) q1 hu
  have f2 := sub (a:=s+2*n) (by omega) (by omega) q2 hx.2
  have f3 := sub (a:=s+3*n) (by omega) (by omega) q3 hu
  rw [show s+n+n=s+2*n by omega] at f1
  rw [show s+2*n+n=s+3*n by omega] at f2
  rw [show s+3*n+n=s+4*n by omega] at f3
  rw [show h-(c-e*b)=h-c+e*b by ring] at f0
  rw [show h-(c+e*b)=h-c-e*b by ring] at f2
  change r*(H (s+4*n)-H s) ≤ model (2*b) r (h-c)+r^2*E
  apply collect hbp.le hh hb.1 hE (show R=63*r/64 from rfl)
  unfold E at f0 f1 f2 f3 ⊢
  linarith only [f0,f1,f2,f3]
theorem curve_energy (k : ℕ) : Energy (B k) (curve k) := by
  intro H w hw hh ht
  have h : ∀ j, Est j (curve k) H w := by
    intro j
    induction j with
    | zero => exact est0 hw hh
    | succ j ih => exact est_step hw ht ih
  have hb : (0:ℝ) < B k := by exact_mod_cast bp k
  have he : 0 ≤ w ((B k)^2)-w 0 := sub_nonneg.mpr (hw (Nat.zero_le _))
  by_cases hm : H 0 < H ((B k)^2)
  · obtain ⟨i,hi⟩ := marked (show H 0 < H (0+(B k)^2) by rwa [zero_add])
    have hd : Block k (curve k) 0 0 1 := by
      refine ⟨Or.inl rfl,?_⟩
      intro j _
      simp
    have hu := h k hd (le_refl (1000000*(B k:ℝ))) hi
    rw [zero_add,sub_zero] at hu
    have hl : tent (B k) (curve k i) ≤ (B k:ℝ) :=
      max_le hb.le (sub_le_self _ (abs_nonneg _))
    unfold model at hu
    have hpos : 0 < 1000000*(B k:ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hu,mul_le_mul_of_nonneg_left hl hpos.le,sq_nonneg (curve k i:ℝ)]
  exact le_trans (sub_nonpos.mpr (le_of_not_gt hm)) (by positivity)
theorem assemble : Plan := by
  intro k
  obtain ⟨p,hp,hc⟩ := pay (B k) (curve k) (bp k) (curve_energy k)
  exact ⟨curve k,p,fun i hi => ⟨(edges hi).1.le,hp i hi⟩,
    fun i j hi hj => ⟨gentle hi hj,hc i j hi hj⟩⟩
end Sky
open Sky
theorem goal : (
  let sq := fun (x y : ℤ × ℤ) => (x.1-y.1)^2 + (x.2-y.2)^2
  ∃ C T : ℕ, 1 ≤ C ∧ 1 ≤ T ∧ ∀ t : ℕ, T ≤ t →
    ∃ (d : ℕ) (A : Finset (ℤ × ℤ)), 4 ≤ d ∧ t*d^2 ≤ C*A.card ∧
      (∀ p ∈ A, sq p (0,0) ≤ ((d:ℤ)*t^2)^2) ∧
      (∀ p ∈ A, ∀ v ∈ A, p ≠ v → ∃ j : ℕ,
        ((d:ℤ)*j+1)^2 ≤ sq p v ∧ sq p v ≤ ((d:ℤ)*(j+1)-1)^2)
) :=
  by
    have claim := assemble
    intro sq
    refine ⟨512000000000000,64,by norm_num,by norm_num,?_⟩
    intro t ht
    let k := Nat.log 2 (t/64)
    let b := B k
    have hb : 0 < b := pow_pos (by decide : 0 < 2) _
    have hl : b ≤ t/64 := Nat.pow_log_le_self 2 (by omega)
    have hh : t/64 < b*2 := by
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t/64)
      rw [pow_succ] at h
      exact h
    obtain ⟨z,p,hu,hs⟩ := claim k
    let d := 1000000000000*b
    let f := pt b z p
    let A := (box b).image f
    have hd : 4 ≤ d := by unfold d; omega
    have safe : ∀ x ∈ box b, ∀ y ∈ box b, x ≠ y → Safe d (f x) (f y) :=
      fun _ hx _ hy h => separate hb hu hs hx hy h
    have hi : Set.InjOn f (box b : Set (ℕ × ℕ)) := by
      intro i hi j hj e
      by_contra he
      obtain ⟨u,hl',_⟩ := safe i hi j hj he
      rw [e] at hl'
      simp only [Sky.Dist,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at hl'
      have hp : 0 < ((d:ℤ)*u+1)^2 := by positivity
      linarith
    have hc : A.card = b^2*(250000000000*b) := by
      unfold A
      rw [Finset.card_image_iff.mpr hi]
      simp [box]
    refine ⟨d,A,hd,?_,?_,?_⟩
    · rw [hc]
      have h : t ≤ 128*b := by omega
      unfold d
      exact (Nat.mul_le_mul_right _ h).trans (le_of_eq (by ring))
    · intro p hp
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      exact inside hb (by omega) hu hx
    · intro u hu' v hv' hne
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu'
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv'
      exact safe x hx y hy (fun h => hne (congrArg f h))
end ProofMeshHelpers
example : proofMeshFrozenType := @goal
end ProofMesh.Node_p953_lattice_density
end

section
namespace ProofMesh.Node_p953_annulus_realization
theorem goal : (
  let sq := fun (x y : ℤ × ℤ) => (x.1-y.1)^2 + (x.2-y.2)^2
  let D := fun (p v : ℝ × ℝ) => Real.sqrt ((p.1-v.1)^2+(p.2-v.2)^2)
  ∀ (t d : ℕ) (A : Finset (ℤ × ℤ)), 4 ≤ d →
    (∀ p ∈ A, sq p (0,0) ≤ ((d:ℤ)*t^2)^2) →
    (∀ p ∈ A, ∀ v ∈ A, p ≠ v → ∃ j : ℕ,
      ((d:ℤ)*j+1)^2 ≤ sq p v ∧ sq p v ≤ ((d:ℤ)*(j+1)-1)^2) →
    ∃ P : Finset (ℝ × ℝ), P.card = A.card ∧
      (∀ p ∈ P, D p (0,0) ≤ (t:ℝ)^2) ∧
      (∀ p ∈ P, ∀ v ∈ P, p ≠ v → ∀ m : ℤ, 1/(d:ℝ) ≤ |D p v - m|)
) :=
  by
    classical
    intro sq D t d A hd hb hs
    have hd4 : (4:ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : 0 < (d:ℝ) := by linarith
    let F (p : ℤ × ℤ) : ℝ × ℝ := (p.1/(d:ℝ), p.2/(d:ℝ))
    have fi : Function.Injective F := by
      intro p v he
      have e₁ : (p.1:ℝ) / d = v.1 / (d:ℝ) := congrArg Prod.fst he
      have e₂ : (p.2:ℝ) / d = v.2 / (d:ℝ) := congrArg Prod.snd he
      apply Prod.ext
      · exact_mod_cast (div_left_inj₀ hd0.ne').mp e₁
      · exact_mod_cast (div_left_inj₀ hd0.ne').mp e₂
    have he (p v : ℤ × ℤ) : (D (F p) (F v) * d)^2 = (sq p v : ℝ) := by
      dsimp [D, F, sq]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      push_cast
      field_simp
    have hn (p v : ℤ × ℤ) : 0 ≤ D (F p) (F v) := Real.sqrt_nonneg _
    refine ⟨A.image F, Finset.card_image_of_injective A fi, ?_, ?_⟩
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      have h0 : F (0,0) = (0,0) := by simp [F]
      rw [← h0]
      have hh : (D (F p) (F (0,0)) * d)^2 ≤ ((d:ℝ)*t^2)^2 := by
        rw [he]
        exact_mod_cast hb p hp
      apply le_of_mul_le_mul_right _ hd0
      rw [mul_comm ((t:ℝ)^2)]
      exact le_of_sq_le_sq hh (by positivity)
    intro x hx y hy hne m
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j,hj,hj'⟩ := hs p hp v hv (fun h => hne (congrArg F h))
    have hl : (d:ℝ)*j+1 ≤ D (F p) (F v)*d := by
      apply le_of_sq_le_sq _ (mul_nonneg (hn p v) hd0.le)
      rw [he]
      exact_mod_cast hj
    have hu : D (F p) (F v)*d ≤ (d:ℝ)*(j+1)-1 := by
      apply le_of_sq_le_sq _ (by nlinarith [(Nat.cast_nonneg (α:=ℝ) j)])
      rw [he]
      exact_mod_cast hj'
    rcases le_or_gt m (j:ℤ) with hm|hm
    · apply le_trans _ (le_abs_self _)
      apply (div_le_iff₀ hd0).mpr
      have h : (m:ℝ) ≤ j := by exact_mod_cast hm
      linarith [mul_le_mul_of_nonneg_left h hd0.le]
    · apply le_trans _ (neg_le_abs _)
      apply (div_le_iff₀ hd0).mpr
      have h : (j:ℝ)+1 ≤ m := by exact_mod_cast (show (j:ℤ)+1 ≤ m by omega)
      linarith [mul_le_mul_of_nonneg_left h hd0.le]
end ProofMesh.Node_p953_annulus_realization
end

section
namespace ProofMesh.Node_m4leaf_core_77032434
theorem goal : (
  (0 < (1 : ℝ)) → (
    let D (a b : ℝ × ℝ) := Real.sqrt ((a.1 - b.1)^2 + (a.2 - b.2)^2)
    ∃ q : ℚ, 0 < q ∧ ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ r : ℝ, (R₀ : ℝ) ≤ r → ∃ (δ : ℝ) (P : Finset (ℝ × ℝ)), 0 < δ ∧ δ ≤ 1/4 ∧ (∀ p ∈ P, D p (0,0) < r - δ) ∧ (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ m : ℤ, δ ≤ |D p q - (m : ℝ)|) ∧ (q : ℝ) * Real.sqrt r ≤ (P.card : ℝ) * δ^2 / 16
  )
) :=
  by
    have p953_lattice_density : (
      let sq := fun (x y : ℤ × ℤ) => (x.1-y.1)^2 + (x.2-y.2)^2
      ∃ C T : ℕ, 1 ≤ C ∧ 1 ≤ T ∧ ∀ t : ℕ, T ≤ t →
        ∃ (d : ℕ) (A : Finset (ℤ × ℤ)), 4 ≤ d ∧ t*d^2 ≤ C*A.card ∧
          (∀ p ∈ A, sq p (0,0) ≤ ((d:ℤ)*t^2)^2) ∧
          (∀ p ∈ A, ∀ v ∈ A, p ≠ v → ∃ j : ℕ,
            ((d:ℤ)*j+1)^2 ≤ sq p v ∧ sq p v ≤ ((d:ℤ)*(j+1)-1)^2)
    ) := ProofMesh.Node_p953_lattice_density.goal
    have p953_annulus_realization : (
      let sq := fun (x y : ℤ × ℤ) => (x.1-y.1)^2 + (x.2-y.2)^2
      let D := fun (p v : ℝ × ℝ) => Real.sqrt ((p.1-v.1)^2+(p.2-v.2)^2)
      ∀ (t d : ℕ) (A : Finset (ℤ × ℤ)), 4 ≤ d →
        (∀ p ∈ A, sq p (0,0) ≤ ((d:ℤ)*t^2)^2) →
        (∀ p ∈ A, ∀ v ∈ A, p ≠ v → ∃ j : ℕ,
          ((d:ℤ)*j+1)^2 ≤ sq p v ∧ sq p v ≤ ((d:ℤ)*(j+1)-1)^2) →
        ∃ P : Finset (ℝ × ℝ), P.card = A.card ∧
          (∀ p ∈ P, D p (0,0) ≤ (t:ℝ)^2) ∧
          (∀ p ∈ P, ∀ v ∈ P, p ≠ v → ∀ m : ℤ, 1/(d:ℝ) ≤ |D p v - m|)
    ) := ProofMesh.Node_p953_annulus_realization.goal
    exact
      by
        intro hpos D
        obtain ⟨C,T,hC,hT,hpack⟩ := p953_lattice_density
        have hC0 : (0:ℝ) < C := by exact_mod_cast hC
        have hCT : (0:ℚ) < C := by exact_mod_cast hC
        refine ⟨1 / (64*(C:ℚ)), by positivity, (2*T)^2, by nlinarith, ?_⟩
        intro r hr
        push_cast at hr
        have hr0 : 0 ≤ r := (sq_nonneg _).trans hr
        have hs := Real.sq_sqrt hr0
        let t := ⌊Real.sqrt r / 2⌋₊
        have ht : T ≤ t := by
          apply Nat.le_floor
          have hl := le_of_sq_le_sq (hr.trans_eq hs.symm) (Real.sqrt_nonneg _)
          linarith
        have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (hT.trans ht)
        have htl : (t:ℝ) ≤ Real.sqrt r / 2 := Nat.floor_le (by positivity)
        have htu : Real.sqrt r / 2 < (t:ℝ)+1 := Nat.lt_floor_add_one _
        obtain ⟨d,A,hd,hsz,hb,hsep⟩ := hpack t ht
        obtain ⟨P,hcard,hbd,hgap⟩ := p953_annulus_realization t d A hd hb hsep
        have hd4 : (4:ℝ) ≤ d := by exact_mod_cast hd
        have hd0 : 0 < (d:ℝ) := by linarith
        have hδ : 1/(d:ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hd4
        refine ⟨1/(d:ℝ),P, by positivity,hδ,?_,hgap,?_⟩
        · intro p hp
          apply (hbd p hp).trans_lt
          nlinarith [sq_le_sq₀ (by positivity : (0:ℝ) ≤ 2*t) (Real.sqrt_nonneg r) |>.mpr
            (show 2*(t:ℝ) ≤ Real.sqrt r by linarith)]
        · rw [hcard]
          push_cast
          have hsize : (t:ℝ)*d^2 ≤ (C:ℝ)*A.card := by exact_mod_cast hsz
          have hroot : Real.sqrt r ≤ 4*(t:ℝ) := by linarith
          field_simp
          nlinarith [mul_le_mul_of_nonneg_right hroot (sq_nonneg (d:ℝ))]
end ProofMesh.Node_m4leaf_core_77032434
end

section
namespace ProofMesh.Node_p953_robust_point_set_density
theorem goal : (
  let D (a b : ℝ × ℝ) := Real.sqrt ((a.1 - b.1)^2 + (a.2 - b.2)^2)
  ∃ q : ℚ, 0 < q ∧ ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ r : ℝ, (R₀ : ℝ) ≤ r → ∃ (δ : ℝ) (P : Finset (ℝ × ℝ)), 0 < δ ∧ δ ≤ 1/4 ∧ (∀ p ∈ P, D p (0,0) < r - δ) ∧ (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ m : ℤ, δ ≤ |D p q - (m : ℝ)|) ∧ (q : ℝ) * Real.sqrt r ≤ (P.card : ℝ) * δ^2 / 16
) :=
  by
    have m4leaf_pos_77032434 : (0 < (1 : ℝ)) := ProofMesh.Node_m4leaf_pos_77032434.goal
    have m4leaf_core_77032434 : (
      (0 < (1 : ℝ)) → (
        let D (a b : ℝ × ℝ) := Real.sqrt ((a.1 - b.1)^2 + (a.2 - b.2)^2)
        ∃ q : ℚ, 0 < q ∧ ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ r : ℝ, (R₀ : ℝ) ≤ r → ∃ (δ : ℝ) (P : Finset (ℝ × ℝ)), 0 < δ ∧ δ ≤ 1/4 ∧ (∀ p ∈ P, D p (0,0) < r - δ) ∧ (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ m : ℤ, δ ≤ |D p q - (m : ℝ)|) ∧ (q : ℝ) * Real.sqrt r ≤ (P.card : ℝ) * δ^2 / 16
      )
    ) := ProofMesh.Node_m4leaf_core_77032434.goal
    exact
      by
        exact m4leaf_core_77032434 m4leaf_pos_77032434

end ProofMesh.Node_p953_robust_point_set_density
end

section
namespace ProofMesh.Node_p953_no_int_dist_rational_density
theorem goal : (
  (
  letI := Classical.propDecidable;
  ∃ q : ℚ, (0 : ℚ) < q ∧ ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ r : ℝ, (R₀ : ℝ) ≤ r →
    ∃ A : Set (ℝ × ℝ), MeasurableSet A ∧
      (∀ x ∈ A, Real.sqrt (x.1 ^ 2 + x.2 ^ 2) < r) ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b →
        ¬ ∃ m : ℤ, (m : ℝ) = Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)) ∧
      (q : ℝ) * Real.sqrt r ≤ (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).real A
  )
) :=
  by
    have p953_integer_avoiding_box_thickening : (
      let D (a b : ℝ × ℝ) := Real.sqrt ((a.1 - b.1)^2 + (a.2 - b.2)^2)
      ∀ (r δ : ℝ) (P : Finset (ℝ × ℝ)), 0 < δ → δ ≤ 1/4 → (∀ p ∈ P, D p (0,0) < r - δ) → (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ m : ℤ, δ ≤ |D p q - (m : ℝ)|) →
        ∃ A : Set (ℝ × ℝ), MeasurableSet A ∧ (∀ x ∈ A, D x (0,0) < r) ∧ (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ ∃ m : ℤ, (m : ℝ) = D a b) ∧ (P.card : ℝ) * δ^2 / 16 ≤ (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).real A
    ) := ProofMesh.Node_p953_integer_avoiding_box_thickening.goal
    have p953_robust_point_set_density : (
      let D (a b : ℝ × ℝ) := Real.sqrt ((a.1 - b.1)^2 + (a.2 - b.2)^2)
      ∃ q : ℚ, 0 < q ∧ ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ r : ℝ, (R₀ : ℝ) ≤ r → ∃ (δ : ℝ) (P : Finset (ℝ × ℝ)), 0 < δ ∧ δ ≤ 1/4 ∧ (∀ p ∈ P, D p (0,0) < r - δ) ∧ (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ m : ℤ, δ ≤ |D p q - (m : ℝ)|) ∧ (q : ℝ) * Real.sqrt r ≤ (P.card : ℝ) * δ^2 / 16
    ) := ProofMesh.Node_p953_robust_point_set_density.goal
    exact
      by
        obtain ⟨q, hq, R₀, hR₀, hpoints⟩ := p953_robust_point_set_density
        refine ⟨q, hq, R₀, hR₀, fun r hr => ?_⟩
        obtain ⟨δ, P, hδ, hδsmall, hball, hdist, hmass⟩ := hpoints r hr
        obtain ⟨A, hA, hrad, hint, hAvol⟩ := p953_integer_avoiding_box_thickening r δ P hδ hδsmall hball hdist
        refine ⟨A, hA, ?_, hint, hmass.trans hAvol⟩
        simpa using hrad
end ProofMesh.Node_p953_no_int_dist_rational_density
end

section
theorem Conjectures.Erdos.P953 : (
  (
  letI := Classical.propDecidable;
  ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
    ∃ A : Set (ℝ × ℝ), MeasurableSet A ∧
      (∀ x ∈ A, Real.sqrt (x.1 ^ 2 + x.2 ^ 2) < r) ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b →
        ¬ ∃ m : ℤ, (m : ℝ) = Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)) ∧
      c * Real.sqrt r ≤ (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).real A
  )
) :=
  by
    have p953_rat_const_and_nat_threshold : ((∀ (P : ℝ → ℝ → Prop), (∃ q : ℚ, (0 : ℚ) < q ∧ ∃ R₀ : ℕ, 1 ≤ R₀ ∧ P (q : ℝ) (R₀ : ℝ)) → (∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℝ, 1 ≤ r₀ ∧ P c r₀))) := ProofMesh.Node_p953_rat_const_and_nat_threshold.goal
    have p953_no_int_dist_rational_density : (
      (
      letI := Classical.propDecidable;
      ∃ q : ℚ, (0 : ℚ) < q ∧ ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ r : ℝ, (R₀ : ℝ) ≤ r →
        ∃ A : Set (ℝ × ℝ), MeasurableSet A ∧
          (∀ x ∈ A, Real.sqrt (x.1 ^ 2 + x.2 ^ 2) < r) ∧
          (∀ a ∈ A, ∀ b ∈ A, a ≠ b →
            ¬ ∃ m : ℤ, (m : ℝ) = Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)) ∧
          (q : ℝ) * Real.sqrt r ≤ (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).real A
      )
    ) := ProofMesh.Node_p953_no_int_dist_rational_density.goal
    exact
      by exact p953_rat_const_and_nat_threshold _ p953_no_int_dist_rational_density
end

example : proofMeshRootFrozenContract := @Conjectures.Erdos.P953
