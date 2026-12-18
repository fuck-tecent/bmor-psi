import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof002
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof001

/- MoveOrdered05 -/
namespace Chowla05
open Chowla02 Polynomial Finset

/-- The ordered estimate keeps the moving divisor pair inside the sum over
the progression. The more general joint coefficient is stable under swapping
the rows, even when the slope of the first row has sign minus. -/
def OrderedInput : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 →
    ∃ (K c : ℝ) (n₀ : ℕ), 0 < K ∧ 0 < c ∧
    ∀ n d e q : ℕ, n₀ ≤ n → e ≤ d →
      19*((d:ℝ)+e)+6*e+18*q ≤ (1-θ)*n →
    ∀ (S : Finset R3) (M L a b h : R3),
      Box S (n-d-e) → M.natDegree = e → L.natDegree = d →
      ((M.Monic ∧ (L.Monic ∨ (-L).Monic)) ∨ (L.Monic ∧ (-M).Monic)) →
      IsCoprime M L → h ≠ 0 → IsCoprime (M*L) h → M*b-L*a = h →
      (∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
        (L*x+b).Monic ∧ (L*x+b).natDegree = n-e) →
    ∀ mu : R3 → ℤ, IsMobius3 mu →
    ∀ (P : Finset (R3 × R3)) (w : R3 × R3 → ℂ),
      (∀ z ∈ P, Squarefree z.1 ∧ Squarefree z.2 ∧ IsCoprime z.1 z.2 ∧
        (z.1*z.2).natDegree = q) →
      (∀ z ∈ P, ‖w z‖ ≤ 1) →
    ∀ ψ : R3 → ℂ, Character ψ →
      ‖((3:ℂ)^(n-d-e))⁻¹ * ∑ x ∈ S,
        row P w (M*x+a) (L*x+b) * twist (n-d-e) mu M L a b ψ x‖ ≤
        K * (3:ℝ)^(-(c*(n:ℝ)))

end Chowla05

/- MoveOuter05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical

/-- A degree-q allowance for the moving pair is charged only once.
The remaining slack pays for the small fixed repeated parts, either order. -/
theorem moving_margin {n d e q : ℕ} {η : ℝ} (hη : 0 < η)
    (hs : (d:ℝ)+e ≤ η*n/100) (hq : 18*(q:ℝ) ≤ (1-η)*n) :
    19*((d:ℝ)+e)+6*e+18*q ≤ (1-η/2)*n ∧ 19*((e:ℝ)+d)+6*d+18*q ≤ (1-η/2)*n := by
  have hn := mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) n)
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) e]

/-- For an ordered input with margin θ, a single denominator works for
all sufficiently large n. The ambient degree and the larger slope degree
are padded by q together, leaving the progression box unchanged. -/
theorem ordered_axis {θ : ℝ} (hθ : 0 < θ) :
    ∃ R : ℕ, 0 < R ∧ ∀ n d e q : ℕ, R ≤ n → e ≤ d →
      19*((d:ℝ)+e)+6*e+18*q ≤ (1-θ)*n →
      Window (n+q) (d+q) e (n/R) ∧ n+q-(d+q)-e = n-d-e := by
  obtain ⟨R,hR⟩ := exists_nat_gt (1000 / θ)
  have hr : 0 < R := Nat.cast_pos.mp (lt_trans (by positivity) hR)
  refine ⟨R,hr,?_⟩
  intro n d e q hn he hw
  have hx : 1000*((n/R:ℕ):ℝ) ≤ θ*n := by
    have hd : ((n/R:ℕ):ℝ) * R ≤ n := by exact_mod_cast Nat.div_mul_le_self n R
    have h₁ := mul_le_mul_of_nonneg_left hd hθ.le
    have h₂ := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hθ).mp hR).le
      (Nat.cast_nonneg (α := ℝ) (n/R))
    linarith
  refine ⟨⟨(Nat.le_div_iff_mul_le hr).mpr (by simpa using hn), ?_⟩,by omega⟩
  rw [min_eq_right (by omega : e ≤ d+q)]
  have h : 19*((d:ℝ)+q+e)+6*e+1000*((n/R:ℕ):ℝ) ≤ (n:ℝ)+q := by linarith
  exact_mod_cast h

/-- The same axis can be selected at fixed original margin η before
choosing the two tail degrees or the original divisor boxes. -/
theorem moving_axis {η : ℝ} (hη : 0 < η) :
    ∃ R : ℕ, 0 < R ∧ ∀ n d e q : ℕ, R ≤ n → e ≤ d →
      (d:ℝ)+e ≤ η*n/100 → 18*(q:ℝ) ≤ (1-η)*n →
      Window (n+q) (d+q) e (n/R) ∧ n+q-(d+q)-e = n-d-e := by
  obtain ⟨R,hR⟩ := exists_nat_gt (2000 / η)
  have hr : 0 < R := Nat.cast_pos.mp (lt_trans (by positivity) hR)
  refine ⟨R,hr,?_⟩
  intro n d e q hn he hs ht
  apply enlarged_window ((Nat.le_div_iff_mul_le hr).mpr (by simpa using hn)) hη he hs ht
  have hd : ((n/R:ℕ):ℝ) * R ≤ n := by exact_mod_cast Nat.div_mul_le_self n R
  have h₁ := mul_le_mul_of_nonneg_left hd hη.le
  have h₂ := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hη).mp hR).le
    (Nat.cast_nonneg (α := ℝ) (n/R))
  linarith

/-- Swap both the divisor labels and the factors. The additive twist is
unchanged on the original progression box. -/
theorem ordered_swap (S : Finset R3) (N : ℕ) (mu : R3 → ℤ)
    (M L a b : R3) (ψ : R3 → ℂ) (P : Finset (R3 × R3)) (w : R3 × R3 → ℂ) :
    (∑ x ∈ S, row (P.image Prod.swap) (w ∘ Prod.swap) (L*x+b) (M*x+a) *
      twist N mu L M b a ψ x) =
    ∑ x ∈ S, row P w (M*x+a) (L*x+b) * twist N mu M L a b ψ x := by
  refine sum_congr rfl fun x _ => ?_
  rw [row_swap, twist, twist, mul_right_comm (ψ (x-X^N))]

theorem ordered_pairs_swap {q : ℕ} {P : Finset (R3 × R3)} {w : R3 × R3 → ℂ}
    (hP : ∀ z ∈ P, Squarefree z.1 ∧ Squarefree z.2 ∧ IsCoprime z.1 z.2 ∧
      (z.1*z.2).natDegree = q)
    (hw : ∀ z ∈ P, ‖w z‖ ≤ 1) :
    (∀ z ∈ P.image Prod.swap, Squarefree z.1 ∧ Squarefree z.2 ∧ IsCoprime z.1 z.2 ∧
      (z.1*z.2).natDegree = q) ∧ (∀ z ∈ P.image Prod.swap, ‖(w ∘ Prod.swap) z‖ ≤ 1) := by
  constructor
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂,hc,hd⟩ := hP _ hy
    exact ⟨h₂,h₁,hc.symm,(congrArg natDegree (mul_comm y.2 y.1)).trans hd⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    simpa only [Function.comp_apply, Prod.swap_swap] using hw y hy

namespace Data
variable {n d e i j : ℕ}

def movingSign (A : Data n d e) (z : R3 × R3) : ℂ :=
  (A.mu z.1 : ℂ) * (A.mu z.2 : ℂ)

theorem movingSign_bound (A : Data n d e) (z : R3 × R3) : ‖A.movingSign z‖ ≤ 1 := by
  rw [movingSign, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mu_bound A.hmu _)).trans (mu_bound A.hmu _)

theorem moving_labels (A : Data n d e) (a b : R3) {Sd Se : Finset R3}
    (hSd : Box Sd i) (hSe : Box Se j) :
    ∀ z ∈ movingPairs05 Sd Se a b A.h,
      Squarefree z.1 ∧ Squarefree z.2 ∧ IsCoprime z.1 z.2 ∧ (z.1*z.2).natDegree = i+j := by
  intro z hz
  obtain ⟨hm,h₁,h₂,hc,_⟩ := mem_filter.mp hz
  obtain ⟨hd,he⟩ := mem_product.mp hm
  obtain ⟨hu,hu'⟩ := (hSd _).mp hd
  obtain ⟨hv,hv'⟩ := (hSe _).mp he
  exact ⟨h₁,h₂,hc,by rw [hu.natDegree_mul hv,hu',hv']⟩

theorem moving_weight_twist (A : Data n d e) (S Sd Se : Finset R3) (a b u v : R3)
    (N : ℕ) (ψ : R3 → ℂ) :
    (∑ x ∈ S, A.movingWeight a b u v N Sd Se x * ψ (x-X^N)) =
      ((3:ℂ)^N)⁻¹ * ∑ x ∈ S,
        row (movingPairs05 Sd Se a b A.h) A.movingSign (b*x+u) (C A.lam*a*x+v) *
          twist N A.mu b (C A.lam*a) u v ψ x := by
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold movingWeight movingSum row twist movingSign
  ac_rfl

end Data

/-- The sign of the leading coefficient is transferred by the slope.
Only the row order and h ↦ -h change in the second case. -/
theorem moving_of_ordered (H : OrderedInput) : MovingInput := by
  intro η hη hη'
  obtain ⟨K,c,n₀,hK,hc,ho⟩ := H (η/2) (by positivity) (by linarith)
  refine ⟨K,c,n₀,hK,hc,?_⟩
  intro n d e hn ht A a b ha hb _ _ hab hh hs S hS u v _ hv hrows
    Sd Se i j hi hj hSd hSe ψ hp
  have hq : 18*((i+j:ℕ):ℝ) ≤ (1-η)*n := by
    unfold Triangle at ht
    rw [Nat.cast_add]
    exact le_trans (mul_le_mul_of_nonneg_left
      (add_le_add (Nat.cast_le.mpr hi) (Nat.cast_le.mpr hj)) (by norm_num)) ht
  obtain ⟨h₁,h₂⟩ := moving_margin hη hs hq
  let L := C A.lam*a
  have hL : L = a ∨ L = -a := by
    rcases A.hl with h|h
    · left; simp [L,h]
    · right; simp [L,h]
  have hd : L.natDegree = a.natDegree := by
    rcases hL with h|h <;> simp [h]
  have hm : L.Monic ∨ (-L).Monic := by
    rcases hL with h|h
    · exact Or.inl (h.symm ▸ ha)
    · right; rwa [h,neg_neg]
  have hcop : IsCoprime b L := by
    rcases hL with h|h
    · rw [h]; exact hab.symm
    · rw [h]; exact hab.symm.neg_right
  have hdet : IsCoprime (b*L) A.h := by
    rcases hL with h|h
    · rw [h, mul_comm]; exact hh
    · rw [h, mul_neg, mul_comm]; exact hh.neg_left
  have heq : b*v-L*u = A.h := by rw [hv]; exact add_sub_cancel_left _ _
  let P := movingPairs05 Sd Se a b A.h
  have hP := A.moving_labels a b hSd hSe
  have hw : ∀ z ∈ P, ‖A.movingSign z‖ ≤ 1 := fun z _ => A.movingSign_bound z
  rw [A.moving_weight_twist]
  rcases le_total b.natDegree a.natDegree with hba|hab'
  · exact ho n _ _ _ hn hba h₁ S b L u v A.h hS rfl hd (.inl ⟨hb,hm⟩)
      hcop A.hh hdet heq hrows A.mu A.hmu P A.movingSign hP hw ψ hp
  · have hS' : Box S (n-b.natDegree-a.natDegree) := by
      rw [show n-b.natDegree-a.natDegree = n-a.natDegree-b.natDegree by omega]
      exact hS
    have hmon : (L.Monic ∧ (b.Monic ∨ (-b).Monic)) ∨ (b.Monic ∧ (-L).Monic) :=
      hm.elim (fun h => .inl ⟨h,.inl hb⟩) (fun h => .inr ⟨hb,h⟩)
    have heq' : L*u-b*v = -A.h := by rw [← heq,neg_sub]
    have hdet' : IsCoprime (L*b) (-A.h) := by rw [mul_comm]; exact hdet.neg_right
    obtain ⟨hP',hw'⟩ := ordered_pairs_swap hP hw
    have H' := ho n _ _ _ hn hab' h₂ S L b v u (-A.h) hS' hd rfl hmon
      hcop.symm (neg_ne_zero.mpr A.hh) hdet' heq'
      (fun x hx => ⟨(hrows x hx).2.2.1,(hrows x hx).2.2.2,(hrows x hx).1,(hrows x hx).2.1⟩)
      A.mu A.hmu (P.image Prod.swap) (A.movingSign ∘ Prod.swap) hP' hw' ψ hp
    rw [ordered_swap,show n-b.natDegree-a.natDegree = n-a.natDegree-b.natDegree by omega] at H'
    exact H'

end Chowla05

/- CopMainTail05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {n d e N : ℕ} {a b F G u v : R3}

/-- Recombine the three screens before removing any of them. The first
argument is the progression normalization, and the fixed coefficients are
kept outside the moving-divisor sum. -/
theorem copMain_mul (z H I J f g U V D M T : ℂ)
    (he : I*J*H*f*g * D * M = I*J*H*f*g * T) :
    z * (H * (I*f * (U*D)) * (J*g * (V*M))) =
      (U*V) * (z * f * g * T * I * J * H) := by
  calc
    _ = z * (U*V) * (I*J*H*f*g * D * M) := by ac_rfl
    _ = _ := by rw [he]; ac_rfl

namespace Data

/-- The frozen weight on a tail fiber is a product of signed complementary
divisor sums. The two squarefree conditions are part of the factors. -/
theorem tailRow_split (P : Data n d e) (ha : a.Monic) (hb : b.Monic)
    (hf : F.Monic) (hg : G.Monic) (he : P.tailShift (a*F) = b*G) :
    P.tailRow a b (a*F) F G = P.J (a*F) *
      (copScreen a F * (P.mu F : ℂ) *
        ∑ U ∈ copFixed a d, (P.mu (a /ₘ U) : ℂ) * copSigned P.mu (copBox (d-U.natDegree)) F) *
      (copScreen b G * (P.mu G : ℂ) *
        ∑ V ∈ copFixed b e, (P.mu (b /ₘ V) : ℂ) * copSigned P.mu (copBox (e-V.natDegree)) G) := by
  rw [← copSigned_split P.hmu ha hf P.hMd, ← copSigned_split P.hmu hb hg P.hMe]
  unfold tailRow tailCore tailGood
  rw [he]
  by_cases h₁ : Squarefree F ∧ IsCoprime a F <;>
    by_cases h₂ : Squarefree G ∧ IsCoprime b G <;> simp [h₁,h₂]

theorem tailRow_screened (P : Data n d e) (ha : a.Monic) (hb : b.Monic)
    (huv : b*v = C P.lam*a*u + P.h) (N : ℕ) (x : R3)
    (hf : (b*x+u).Monic) (hg : (C P.lam*a*x+v).Monic) :
    ((3:ℂ)^N)⁻¹ * P.tailRow a b (a*(b*x+u)) (b*x+u) (C P.lam*a*x+v) =
      ∑ U ∈ copFixed a d, ∑ V ∈ copFixed b e, P.screenedWeight a b u v N U V x := by
  have he : C P.lam*(a*(b*x+u))+P.h = b*(C P.lam*a*x+v) := by
    rw [mul_add b (C P.lam*a*x), huv]
    ring
  rw [P.tailRow_split ha hb hf hg he]
  simp_rw [mul_sum, sum_mul, mul_sum]
  rw [sum_comm (s := copFixed b e)]
  refine sum_congr rfl fun U _ => sum_congr rfl fun V _ => ?_
  exact copMain_mul _ _ _ _ _ _ _ _ _ _ _ (movingPairs05_sum
    (copBox (d-U.natDegree)) (copBox (e-V.natDegree)) P.hmu
    (copScreen_spec a) (copScreen_spec b) P.hc P.hl he)

theorem MovingBound.tailRow {P : Data n d e} {S : Finset R3} {K : ℝ}
    (hM : P.MovingBound a b u v N S K) (ha : a.Monic) (hb : b.Monic)
    (huv : b*v = C P.lam*a*u + P.h)
    (hrows : ∀ x ∈ S, (b*x+u).Monic ∧ (b*x+u).natDegree = n-a.natDegree ∧
      (C P.lam*a*x+v).Monic ∧ (C P.lam*a*x+v).natDegree = n-b.natDegree)
    (χ : R3 → ℂ) (hχ : Character χ) :
    ‖((3:ℂ)^N)⁻¹ * ∑ x ∈ S, χ (x-X^N) *
      P.tailRow a b (a*(b*x+u)) (b*x+u) (C P.lam*a*x+v)‖ ≤ P.movingCost a b K := by
  have he : copTwists S (fun x => x-X^N)
      (fun x => ((3:ℂ)^N)⁻¹ * P.tailRow a b (a*(b*x+u)) (b*x+u) (C P.lam*a*x+v))
      (P.movingCost a b K) := by
    refine (hM.screened ha hb).congr fun x hx => ?_
    exact (P.tailRow_screened ha hb huv N x (hrows x hx).1 (hrows x hx).2.2.1).symm
  rw [mul_sum]
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_))) (he χ hχ)
  intro x _
  ac_rfl

theorem MovingBound.tailRow_uniform {P : Data n d e} {S : Finset R3} {K : ℝ} {k : ℕ}
    (hM : P.MovingBound a b u v N S K) (ha : a.Monic) (hb : b.Monic)
    (huv : b*v = C P.lam*a*u + P.h)
    (hrows : ∀ x ∈ S, (b*x+u).Monic ∧ (b*x+u).natDegree = n-a.natDegree ∧
      (C P.lam*a*x+v).Monic ∧ (C P.lam*a*x+v).natDegree = n-b.natDegree)
    (hd : a.natDegree ≤ n) (he : b.natDegree ≤ n)
    (hk : 0 < k) (hn : divThreshold 1 k ≤ n) (hK : 0 ≤ K)
    (χ : R3 → ℂ) (hχ : Character χ) :
    ‖((3:ℂ)^N)⁻¹ * ∑ x ∈ S, χ (x-X^N) *
      P.tailRow a b (a*(b*x+u)) (b*x+u) (C P.lam*a*x+v)‖ ≤ (3:ℝ)^(5*(n/k)) * K :=
  (hM.tailRow ha hb huv hrows χ hχ).trans
    (P.movingCost_bound ha.ne_zero hb.ne_zero hd he hk hn hK)

end Data
end
end Chowla05

/- TailTransfer05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical

variable {n d e k : ℕ} {a b u v : R3}

/-- Summing the exact ratio between the two normalizations costs one
per degree, including degree zero. -/
theorem tailBox_mass (k : ℕ) :
    ∑ a ∈ tailBox k, ((3:ℝ)^a.natDegree)⁻¹ ≤ 3*(k:ℝ) := by
  choose M hM using affine05_box
  have h : ∀ a ∈ tailBox k, a.natDegree ∈ range (3*k) :=
    fun _ ha => mem_range.mpr (mem_tailBox.mp ha).2.2
  rw [← sum_fiberwise_of_maps_to' h (fun j => ((3:ℝ)^j)⁻¹)]
  calc
    _ ≤ ∑ _j ∈ range (3*k), (1:ℝ) := by
      refine sum_le_sum fun j _ => ?_
      have hs : (tailBox k).filter (fun a => a.natDegree = j) ⊆ M j := by
        intro a ha
        obtain ⟨ha',hd⟩ := mem_filter.mp ha
        exact (hM j a).mpr ⟨(mem_tailBox.mp ha').1,hd⟩
      rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast (card_le_card hs).trans_eq (monicBoxCard (hM j))
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_mul, Nat.cast_ofNat, mul_one]

namespace Data

/-- The CRT substitution applies to an arbitrary signed weight on the two
quotients. Only the additive phase and the density factor are separated. -/
theorem tailAffine (A : Data n d e) (hn : a.natDegree + b.natDegree ≤ n)
    (ha : a.Monic) (hb : b.Monic) (hc : IsCoprime a b)
    {S : Finset R3} (hS : Box S (n-a.natDegree-b.natDegree)) (hu : u.degree < b.degree)
    (heq : b*v = C A.lam*a*u + A.h) (W : R3 → R3 → R3 → ℂ) :
    let N := n-a.natDegree-b.natDegree
    A.tailWeighted a b W =
      ((3:ℂ)^(a.natDegree+b.natDegree))⁻¹ * (A.ψ (a*(b*X^N+u)-X^n) *
        (((3:ℂ)^N)⁻¹ * ∑ x ∈ S, A.ψ (a*b*(x-X^N)) *
          W (a*(b*x+u)) (b*x+u) (C A.lam*a*x+v))) := by
  intro N
  have hs := affine05_reindex hn A.hMn hS ha rfl hb rfl hc A.hl hu heq
    (fun f F G => A.ψ (f-X^n) * W f F G)
  unfold tailWeighted tailShift
  rw [hs, ← affine05_normalize hn]
  apply congrArg (fun z : ℂ => ((3:ℂ)^n)⁻¹ * z)
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hx : a*(b*x+u)-X^n = (a*(b*X^N+u)-X^n) + a*b*(x-X^N) := by ring
  rw [hx, A.hp.2.1, mul_assoc]

/-- A uniform bound for normalized sums over the complementary progression,
with the original signed weights, implies a bound for the full sum. -/
theorem tailTransfer (A : Data n d e) {k : ℕ} (hk : 6*k ≤ n) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ a ∈ tailBox k, ∀ b ∈ tailBox k, IsCoprime a b → IsCoprime (a*b) A.h →
      ∀ (S : Finset R3), Box S (n-a.natDegree-b.natDegree) → ∀ u v : R3,
      u.degree < b.degree → b*v = C A.lam*a*u + A.h →
      (∀ x ∈ S, (b*x+u).Monic ∧ (b*x+u).natDegree = n-a.natDegree ∧
        (C A.lam*a*x+v).Monic ∧ (C A.lam*a*x+v).natDegree = n-b.natDegree) →
      ∀ χ : R3 → ℂ, Character χ →
        ‖((3:ℂ)^(n-a.natDegree-b.natDegree))⁻¹ *
          ∑ x ∈ S, χ (x-X^(n-a.natDegree-b.natDegree)) *
            A.tailRow a b (a*(b*x+u)) (b*x+u) (C A.lam*a*x+v)‖ ≤ B) :
    ‖A.val‖ ≤ (3*(k:ℝ))^2 * B + ‖A.tailError k‖ := by
  let w (a : R3) := ((3:ℝ)^a.natDegree)⁻¹
  have he (a : R3) (ha : a ∈ tailBox k) (b : R3) (hb : b ∈ tailBox k) :
      ‖A.tailFiber a b‖ ≤ w a * w b * B := by
    obtain ⟨hma,_,ha'⟩ := mem_tailBox.mp ha
    obtain ⟨hmb,_,hb'⟩ := mem_tailBox.mp hb
    by_cases hc : IsCoprime a b ∧ IsCoprime (a*b) A.h
    · have hn : a.natDegree+b.natDegree ≤ n := by omega
      obtain ⟨S,hS⟩ := affine05_box (n-a.natDegree-b.natDegree)
      obtain ⟨u,v,hu,heq⟩ := affine05_offsets hmb hc.1 A.hl A.h
      have hrows := affine05_rows hn A.hMn hS hma rfl hmb rfl hu heq A.hs
      have hχ := affine05_character a b A.ψ A.hp.1 A.hp.2.1 A.hp.2.2
      have hbound := hf a ha b hb hc.1 hc.2 S hS u v hu heq hrows (fun x => A.ψ (a*b*x)) hχ
      have hrew := A.tailAffine hn hma hmb hc.1 hS hu heq (A.tailRow a b)
      dsimp only at hrew
      rw [tailFiber, hrew, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, norm_mul,
        A.hp.2.2, one_mul, pow_add, mul_inv]
      exact mul_le_mul_of_nonneg_left hbound (by positivity)
    rw [A.tailFiber_zero hma hmb hc, norm_zero]
    unfold w
    positivity
  rw [A.tailSplit k]
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  calc
    _ ≤ ∑ a ∈ tailBox k, ∑ b ∈ tailBox k, w a * w b * B := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
      exact (norm_sum_le _ _).trans (sum_le_sum (he a ha))
    _ = (∑ a ∈ tailBox k, w a)^2 * B := by
      rw [sq, sum_mul_sum]
      simp_rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (sum_nonneg fun a _ => by positivity) (tailBox_mass k) 2) hB

end Data
end Chowla05

/- TailError05 -/
/-! Absolute values are used here only on exceptional rows. The count
of exceptional inputs includes the full factor 2(n+1). -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical

variable {n d e m k K j t : ℕ}

theorem tail_divisor_bound {f : R3} {S : Finset R3} {mu : R3 → ℤ}
    {i : ℕ} (hS : Box S i) (hmu : IsMobius3 mu) (hK : 0 < K) (hm : divThreshold 1 K ≤ m)
    (hf : f.Monic) (hd : f.natDegree ≤ m) :
    ‖(((S.filter (fun D => f %ₘ D = 0)).sum (fun D => mu (f /ₘ D)) : ℤ) : ℂ)‖ ≤
      (3:ℝ)^(m/K) := by
  let T := S.filter (fun D => f %ₘ D = 0)
  have ht : T.card ≤ 3^(m/K) := by
    refine divUniform (by decide : 0 < 1) hK hm hf.ne_zero (by rwa [one_mul]) ?_
    intro D hD
    obtain ⟨hs,ht⟩ := mem_filter.mp hD
    exact (modByMonic_eq_zero_iff_dvd ((hS D).mp hs).1).mp ht
  rw [Int.cast_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _D ∈ T, (1:ℝ) := sum_le_sum (fun _ _ => mu_bound hmu _)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast ht

namespace Data

theorem tailTerm_bound (A : Data n d e) (hK : 0 < K) (hm : divThreshold 1 K ≤ m)
    (hn : n ≤ m) {f : R3} (hf : f ∈ A.Mn) : ‖A.tailTerm f‖ ≤ (3:ℝ)^(m/K) * 3^(m/K) := by
  obtain ⟨hf₀,hf₁⟩ := (A.hMn f).mp hf
  obtain ⟨hg₀,hg₁⟩ := (A.hMn _).mp (A.hs f hf)
  have hJ : ‖A.J f‖ ≤ 1 := by
    by_cases h : IsCoprime f A.h
    · rw [(A.hc f).1 h,norm_one]
    · rw [(A.hc f).2 h,norm_zero]
      exact zero_le_one
  rw [tailTerm, tailCore, norm_mul, A.hp.2.2, one_mul, norm_mul, norm_mul]
  have h₁ := tail_divisor_bound A.hMd A.hmu hK hm hf₀ (hf₁.trans_le hn)
  have h₂ := tail_divisor_bound A.hMe A.hmu hK hm hg₀ (hg₁.trans_le hn)
  exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) hJ).trans h₁) h₂
    (norm_nonneg _) (by positivity)

theorem tailBad_card (A : Data n d e) (k : ℕ) :
    (A.tailBad k).card ≤ 2 * ((n+1) * 3^(n-k)) := tail05_both_card A.hMn A.hl A.hs k

/-- The bounds for the divisor counts may use a padded degree m ≥ n,
which allows a uniform estimate even below the asymptotic threshold. -/
theorem tailError_budget (A : Data n d e) (hk : k ≤ n) (hK : 0 < K) (hn : n ≤ m)
    (hm : divThreshold 1 K ≤ m) (hpoly : 2*(n+1) ≤ 3^(m/K))
    (hj : 3*(m/K)+j ≤ k+t) :
    ‖A.tailError k‖ ≤ (3:ℝ)^t * ((3:ℝ)^j)⁻¹ := by
  have hcard : (A.tailBad k).card ≤ 3^(m/K) * 3^(n-k) := by
    refine (A.tailBad_card k).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hpoly
  have hnum : (A.tailBad k).card * (3^(m/K) * 3^(m/K)) * 3^j ≤ 3^n * 3^t := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)).trans ?_
    simp only [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [tailError, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat,
    inv_mul_le_iff₀ (by positivity), ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  have he := sum_le_card_nsmul (A.tailBad k) (fun f => ‖A.tailTerm f‖)
    ((3:ℝ)^(m/K) * 3^(m/K)) (fun _ hf => A.tailTerm_bound hK hm hn (mem_filter.mp hf).1)
  rw [nsmul_eq_mul] at he
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  exact_mod_cast hnum

theorem tailError_rate (r : ℕ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d e : ℕ} (A : Data n d e),
      ‖A.tailError (n/r)‖ ≤ C * (3:ℝ)^(-(((↑(4*r : ℕ)):ℝ)⁻¹ * n)) := by
  let K := 4*r
  let N := divThreshold 1 K + (2+2*(K*(1+1)))*(K*(1+1))
  let t := 3*(N+1)
  have hK : 0 < K := by unfold K; omega
  refine ⟨(3:ℝ)^t * 3, by positivity, ?_⟩
  intro n d e A
  let m := n+N
  have hn : n ≤ m := Nat.le_add_right _ _
  have hm : divThreshold 1 K ≤ m := (Nat.le_add_right _ _).trans (Nat.le_add_left _ n)
  have hpoly : 2*(n+1) ≤ 3^(m/K) := by
    refine (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hn 1)).trans ?_
    simpa only [pow_one] using divPoly 2 1 K m hK
      ((Nat.le_add_left _ (divThreshold 1 K)).trans (Nat.le_add_left _ n))
  have h₁ : m/K ≤ n/K + 1 + N := by
    have hx : n < (n/K+1)*K := (Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_self _)
    have hy : N ≤ N*K := Nat.le_mul_of_pos_right N hK
    have hz : m < (n/K+1+N)*K := by rw [Nat.add_mul]; exact Nat.add_lt_add_of_lt_of_le hx hy
    exact ((Nat.div_lt_iff_lt_mul hK).mpr hz).le
  have h₂ : 4*(n/K) ≤ n/r := by
    apply (Nat.le_div_iff_mul_le hr).mpr
    rw [show 4*(n/K)*r = n/K*K by unfold K; ring]
    exact Nat.div_mul_le_self n K
  have hj : 3*(m/K)+n/K ≤ n/r+t := by unfold t; omega
  refine (A.tailError_budget (Nat.div_le_self n r) hK hn hm hpoly hj).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (axisRate_real hK n) (by positivity)

end Data
end Chowla05

/- CopMainRate05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical

variable {n d e k j M r : ℕ}

namespace Data

/-- The moving-divisor sums needed for each pair of repeated factors.
The short intercept u is the canonical choice in the CRT construction. -/
def MovingRows (P : Data n d e) (k : ℕ) (K : ℝ) : Prop :=
  ∀ a ∈ tailBox k, ∀ b ∈ tailBox k, IsCoprime a b → IsCoprime (a*b) P.h →
    ∀ (S : Finset R3), Box S (n-a.natDegree-b.natDegree) → ∀ u v : R3,
    u.degree < b.degree → b*v = C P.lam*a*u + P.h →
    (∀ x ∈ S, (b*x+u).Monic ∧ (b*x+u).natDegree = n-a.natDegree ∧
      (C P.lam*a*x+v).Monic ∧ (C P.lam*a*x+v).natDegree = n-b.natDegree) →
      P.MovingBound a b u v (n-a.natDegree-b.natDegree) S K

/-- The powers of 3 pay for exactly three local screens and the two
divisor counts on the fixed repeated factors. -/
theorem MovingRows.bound {P : Data n d e} {K : ℝ} (hM : P.MovingRows k K)
    (hk : 6*k ≤ n) (hj : 0 < j) (hn : divThreshold 1 j ≤ n) (hK : 0 ≤ K) :
    ‖P.val‖ ≤ (3*(k:ℝ))^2 * ((3:ℝ)^(5*(n/j)) * K) + ‖P.tailError k‖ := by
  refine P.tailTransfer hk (by positivity) ?_
  intro a ha b hb hab hcop S hS u v hu huv hrows
  obtain ⟨hma,_,hda⟩ := mem_tailBox.mp ha
  obtain ⟨hmb,_,hdb⟩ := mem_tailBox.mp hb
  exact (hM a ha b hb hab hcop S hS u v hu huv hrows).tailRow_uniform
    hma hmb huv hrows (by omega) (by omega) hj hn hK

/-- Below the asymptotic threshold use a padded degree uniformly.
At k = 0 the exceptional set is the whole box. -/
theorem moving_small (P : Data n d e) (hj : 0 < j)
    (hm : divThreshold 1 j ≤ M) (hn : n ≤ M) (hp : 2*(M+1) ≤ 3^(M/j)) :
    ‖P.val‖ ≤ (3:ℝ)^(3*(M/j)) := by
  have he : tailBox 0 = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun a ha => ?_
    have := (mem_tailBox.mp ha).2.2
    omega
  have hs := P.tailError_budget (k := 0) (j := 0) (t := 3*(M/j))
    (Nat.zero_le _) hj hn hm ((Nat.mul_le_mul_left 2 (Nat.add_le_add_right hn 1)).trans hp)
    (by omega)
  rw [P.tailSplit 0, he, sum_empty, zero_add]
  simpa only [pow_zero, inv_one, mul_one] using hs

end Data

def copMainThreshold (j : ℕ) : ℕ := (9 + 2*(j*(2+1)))*(j*(2+1))

theorem copMain_poly (hj : 0 < j) (hm : copMainThreshold j ≤ n) :
    9*(n+1)^2 ≤ 3^(n/j) := divPoly 9 2 j n hj hm

theorem copMain_discount {C c : ℝ} (hC : 0 < C)
    (hj : 0 < j) (hcj : 6 ≤ c/2*(j:ℝ)) (hn : copMainThreshold j ≤ n) :
    (3*((n/r:ℕ):ℝ))^2 * ((3:ℝ)^(5*(n/j)) * (C * 3^(-(c*(n:ℝ))))) ≤
      C * 3^(-((c/2)*(n:ℝ))) := by
  have hp : (3*((n/r:ℕ):ℝ))^2 ≤ (3:ℝ)^(n/j) := by
    have hp' : (3*(n/r))^2 ≤ 3^(n/j) := by
      rw [mul_pow]
      refine le_trans ?_ (copMain_poly hj hn)
      exact Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left
        ((Nat.div_le_self n r).trans (Nat.le_succ n)) _)
    exact_mod_cast hp'
  have hq : ((6*(n/j) : ℕ):ℝ) ≤ c/2*(n:ℝ) := by
    apply (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hj : 0 < (j:ℝ))).mp
    have hh : (((n/j : ℕ) : ℝ) * j) ≤ (n:ℝ) := by exact_mod_cast Nat.div_mul_le_self n j
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_right_comm (c / 2)]
    exact mul_le_mul hcj hh (by positivity) (by linarith)
  refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans ?_
  rw [← mul_assoc, ← pow_add, show n/j + 5*(n/j) = 6*(n/j) by omega, mul_left_comm,
    ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ) < 3)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hC.le

/-- Sufficiently large degrees suffice for the moving-divisor input.
All costs are absorbed into constants independent of n,d,e and the data. -/
theorem moving_exponential {R : ℕ → ℕ → ℕ → Prop} {r N : ℕ} {C c : ℝ}
    (hr : 6 ≤ r) (hC : 0 < C) (hc : 0 < c)
    (hM : ∀ n d e : ℕ, N ≤ n → R n d e → ∀ P : Data n d e,
      P.MovingRows (n/r) (C * (3:ℝ)^(-(c*(n:ℝ))))) : Exponential R := by
  obtain ⟨j, hjc⟩ := exists_nat_gt (12/c)
  have hj : 0 < j := Nat.cast_pos.mp (lt_trans (by positivity) hjc)
  have hcj : 6 ≤ c/2*(j:ℝ) := by linarith [(div_lt_iff₀ hc).mp hjc]
  obtain ⟨D,hD,hE⟩ := Data.tailError_rate r (by omega)
  let β := (((4*r:ℕ):ℝ))⁻¹
  have hβ : 0 < β := by
    have hr' : 0 < r := by omega
    unfold β
    positivity
  let α := min (c/2) β
  have hα : 0 < α := lt_min (by positivity) hβ
  let T := max N (max (divThreshold 1 j) (copMainThreshold j))
  let B := (3:ℝ)^(3*(T/j)) * 3^(α*(T:ℝ))
  have hB : 0 < B := by unfold B; positivity
  refine ⟨C+D+B, α, by positivity, hα, ?_⟩
  intro n d e _ hR P
  have ht : N ≤ T ∧ divThreshold 1 j ≤ T ∧ copMainThreshold j ≤ T :=
    ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  by_cases hn : T ≤ n
  · have hkn : 6*(n/r) ≤ n := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ hr).trans (Nat.div_mul_le_self _ _)
    have hu := (hM n d e (ht.1.trans hn) hR P).bound hkn hj (ht.2.1.trans hn) (by positivity)
    have hv := copMain_discount (r := r) hC hj hcj (ht.2.2.trans hn)
    have hpow (z : ℝ) (hz : α ≤ z) :
        (3:ℝ)^(-(z*(n:ℝ))) ≤ 3^(-(α*(n:ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (neg_le_neg (mul_le_mul_of_nonneg_right hz (by positivity)))
    refine hu.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le)
      (by positivity : 0 ≤ (3:ℝ)^(-(α*(n:ℝ)))))
    rw [add_mul]
    exact add_le_add (hv.trans (mul_le_mul_of_nonneg_left (hpow _ (min_le_left _ _)) hC.le))
      ((hE P).trans (mul_le_mul_of_nonneg_left (hpow _ (min_le_right _ _)) hD.le))
  · have ht' : 2*(T+1) ≤ 3^(T/j) :=
      (Nat.mul_le_mul (by decide : 2 ≤ 9) (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)).trans
        (copMain_poly hj ht.2.2)
    have hn' := le_of_not_ge hn
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3), ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ C+D))
    exact mul_le_mul (P.moving_small hj ht.2.1 hn' ht')
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hn') hα.le)) (by positivity) (by positivity)

end Chowla05

/- TailMacro05 -/
namespace Chowla05

/-- No extra assumption on the small degrees is needed. The denominator
is chosen from the margin before any of n, d, e or the rows are chosen. -/
theorem triangleExponential_of_moving (H : MovingInput) : Macro := by
  refine triangleExponential_iff.mpr ?_
  intro η hη hη'
  obtain ⟨K,c,n₀,hK,hc,h⟩ := H η hη hη'
  obtain ⟨r,hr,hbound⟩ := tail_choose_den hη hη'
  refine moving_exponential (N := n₀) hr hK hc ?_
  intro n d e hn ht A a ha b hb hab hh
  obtain ⟨hma,hpa,_⟩ := mem_tailBox.mp ha
  obtain ⟨hmb,hpb,_⟩ := mem_tailBox.mp hb
  exact h n d e hn ht A a b hma hmb hpa hpb hab hh (hbound n a ha b hb)

end Chowla05

/- Rate05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical

/-- Uniform parameters for both the witness estimate and the sparse
short sum. The actual second slope has degree at most d+q. -/
structure Rates (n d e q r k l u K : ℕ) : Prop where
  H : Window (n+q) (d+q) e r
  hr : 100 ≤ r
  hs : 200*(n+q) ≤ r*r
  hk : 2*(n+q)+2*r ≤ k*(r/2)
  hl : 0 < l
  hlen : 2*(n+q)+2*r ≤ l*(r/10)
  hu : 1 ≤ u
  hsmall : 10000*u ≤ r
  hdiv : 2*(n+q)/r ≤ 3^u
  hK : Sparse.DivCap (12*(n+q)) K
  hK1 : 1 ≤ K
  hK2 : (K:ℝ)^2 ≤ 3^(u/2)
  hgain : 3*u ≤ Window.m (n+q) (d+q) e r / Sparse.fixedDen l (k+1)
  hcost : Sparse.fixedConstant l (k+1) + (2*k+8*l:ℝ)*(K:ℝ)^2 + k*(K:ℝ)^2 ≤ 3^u
  hSupply : ∀ (S : Finset R3) (M L a b h : R3),
    (∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n+q-(d+q)-e) →
    M.natDegree = e → L.natDegree ≤ d+q →
    ((M.Monic ∧ (L.Monic ∨ (-L).Monic)) ∨ (L.Monic ∧ (-M).Monic)) →
    IsCoprime M L → h ≠ 0 → IsCoprime (M*L) h → M*b-L*a=h →
    (∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n+q-(d+q) ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree ≤ n+q-e) →
    JointData (n+q) (d+q) e r u M L a b h S

namespace Rates
variable {n d e q r k l u K j : ℕ}

/-- The enlarged ambient degree uses only half of the original margin. -/
theorem region {θ : ℝ} (hθ : 0 < θ) (he : e ≤ d)
    (hb : 19*((d:ℝ)+e)+6*e+18*q ≤ (1-θ)*n) :
    19 * (((d+q:ℕ):ℝ) + e) + 6 * min ((d+q:ℕ):ℝ) (e:ℝ) ≤
      (1-θ/2)*((n+q:ℕ):ℝ) := by
  have hq : (q:ℝ) ≤ n := by
    linarith [mul_nonneg hθ.le (Nat.cast_nonneg (α := ℝ) n),
      Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) e, Nat.cast_nonneg (α := ℝ) q]
  rw [min_eq_right (by exact_mod_cast (show e ≤ d+q by omega)), Nat.cast_add, Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left hq hθ.le]

theorem divisor_budget (n j : ℕ) :
    ((↑(3^(n/(8*j)):ℕ)):ℝ)^2 ≤ 3^(n/j/2) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm 8 j, ← Nat.div_div_eq_div_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem fixed_gain (m k l : ℕ) :
    shortGain m k (2*l) = m / Sparse.fixedDen l (k+1) := by
  rw [shortGain, Nat.div_div_eq_div_mul, Sparse.fixedDen]
  congr 1
  ring

theorem cost (k l : ℕ) :
    ∃ N : ℕ, ∀ u K : ℕ, N ≤ u → 1 ≤ K → (K:ℝ)^2 ≤ 3^(u/2) →
      1 ≤ u ∧ k ≤ 3^u ∧
      Sparse.fixedConstant l (k+1) + (2*k+8*l:ℝ)*(K:ℝ)^2 + k*(K:ℝ)^2 ≤ 3^u := by
  obtain ⟨L,hL⟩ := exists_nat_gt
    (Sparse.fixedConstant l (k+1) + (2*k+8*l:ℝ) + k)
  refine ⟨2*L+k+1,?_⟩
  intro u K hu hK hK₂
  have h₁ : L ≤ 3^(u/2) := le_trans (by omega : L ≤ u/2)
    (Nat.lt_pow_self (by decide : 1 < 3)).le
  have h₂ : (1:ℝ) ≤ (K:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hK)
  have hp := Sparse.fixedConstant_pos l (k+1)
  refine ⟨by omega, le_trans (by omega : k ≤ u) (Nat.lt_pow_self (by decide : 1 < 3)).le, ?_⟩
  calc
    _ ≤ (Sparse.fixedConstant l (k+1) + (2*k+8*l:ℝ) + k) * (K:ℝ)^2 := by
      conv_rhs => rw [add_mul, add_mul]
      exact add_le_add (add_le_add (le_mul_of_one_le_right hp.le h₂) le_rfl) le_rfl
    _ ≤ 3^(u/2) * (3:ℝ)^(u/2) :=
      mul_le_mul (hL.le.trans (by exact_mod_cast h₁)) hK₂ (by positivity) (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Both losses are covered by twice the inverse half-exponent. -/
theorem decay (hj : 0 < j) (hu : u = (n+q)/j) (hK : (K:ℝ)^2 ≤ 3^(u/2)) :
    ((K:ℝ)^2) * ((3:ℝ)^u)⁻¹ + ((3:ℝ)^u)⁻¹ ≤
      6 * (3:ℝ)^(-((((2*j:ℕ):ℝ))⁻¹*(n:ℝ))) := by
  have hd : n/(2*j) ≤ u/2 := by
    rw [hu, Nat.div_div_eq_div_mul, Nat.mul_comm 2 j]
    exact Nat.div_le_div_right (Nat.le_add_right _ _)
  have h : (3:ℝ)^(u/2) * ((3:ℝ)^u)⁻¹ ≤ ((3:ℝ)^(n/(2*j)))⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₁ : ((3:ℝ)^u)⁻¹ ≤ ((3:ℝ)^(n/(2*j)))⁻¹ :=
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))).trans h
  have h₂ := axisRate_real (by omega : 0 < 2*j) n
  exact (add_le_add ((mul_le_mul_of_nonneg_right hK (by positivity)).trans h) h₁).trans
    (by linarith only [h₂])

end Rates

/-- Joint parameter selection, uniform in all degrees in the large degree
budget. The fixed denominator for the moment bound is obtained by doubling
the moment parameter in the witness construction. -/
theorem rates (θ : ℝ) (hθ : 0 < θ) (_hθ' : θ < 1) :
    ∃ (C c : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < c ∧
      ∀ n d e q : ℕ, n₀ ≤ n → e ≤ d →
      19*((d:ℝ)+e)+6*e+18*q ≤ (1-θ)*n →
      ∃ r k l u K : ℕ, Rates n d e q r k l u K ∧
        ((K:ℝ)^2)*((3:ℝ)^u)⁻¹ + ((3:ℝ)^u)⁻¹ ≤ C*(3:ℝ)^(-(c*(n:ℝ))) := by
  have ht : 0 < θ/2 := by positivity
  obtain ⟨n₁,h₁⟩ := Window.choose_axis ht
  obtain ⟨k,l,n₂,hk,hl,h₂⟩ := axisScale ht
  have hl' : 0 < 2*l := by omega
  obtain ⟨n₃,h₃⟩ := slopeSupply k (2*l) hk hl'
  obtain ⟨n₄,h₄⟩ := Rates.cost k l
  let j := mainDen k (2*l)
  have hj : 0 < j := mainDen_pos _ _
  let n₅ := divThreshold 12 (8*j)
  refine ⟨6,(((2*j:ℕ):ℝ))⁻¹,n₁+n₂+n₃+n₄*j+n₅,by norm_num,by positivity,?_⟩
  intro n d e q hn he hb
  obtain ⟨r,_,_,hr,_,hwin⟩ := h₁ (n+q) (by omega)
  have H := hwin (d+q) e (Rates.region hθ he hb)
  obtain ⟨hr₀,hs,hk₀,_,hlen⟩ := h₂ (by omega : n₂ ≤ n+q) H hr
  let u := (n+q)/j
  let K := 3^((n+q)/(8*j))
  have hK₁ : 1 ≤ K := show 0 < K by unfold K; positivity
  have hK₂ : (K:ℝ)^2 ≤ 3^(u/2) := Rates.divisor_budget (n+q) j
  have hlarge : n₄ ≤ u := (Nat.le_div_iff_mul_le hj).mpr (by omega)
  obtain ⟨hu,hk₁,hcost⟩ := h₄ u K hlarge hK₁ hK₂
  obtain ⟨hgain,hsmall⟩ := mainGain H hk₀ hl' (rfl : u = (n+q)/mainDen k (2*l))
  rw [Rates.fixed_gain] at hgain
  have hdiv : 2*(n+q)/r ≤ 3^u := by
    have ha : 2*(n+q) ≤ k*r := (show 2*(n+q) ≤ k*(r/2) by omega).trans
      (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
    exact (Nat.div_le_div_right ha).trans ((Nat.mul_div_cancel _ H.pos).le.trans hk₁)
  have hK : Sparse.DivCap (12*(n+q)) K :=
    Sparse.divCap_of_threshold (by decide : 0 < 12) (by omega : 0 < 8*j)
      (by omega : n₅ ≤ n+q)
  have hlen' : 2*(n+q)+2*r ≤ 2*l*(r/10) :=
    hlen.trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨r,k,l,u,K,⟨H,hr₀,hs,hk₀,hl,hlen,hu,hsmall,hdiv,hK,hK₁,hK₂,hgain,hcost,?_⟩,
    Rates.decay hj (rfl : u = (n+q)/j) hK₂⟩
  exact h₃ (by omega : n₃ ≤ n+q) H (by omega) hr₀ hs hk₀ hlen'

end Chowla05

/- Macro05 -/
namespace Chowla05
open Chowla02 Polynomial Finset
open scoped Classical

theorem useGain {a b c x y : ℝ} {u : ℕ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (h₁ : a * 3^(3*u) ≤ b * (c * (x * y)))
    (h₂ : x ≤ 3^u) (h₃ : y ≤ 3^u) :
    a ≤ b * (c * ((3:ℝ)^u)⁻¹) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (3:ℝ)^(3*u))
  refine h₁.trans ?_
  have hxy : x*y ≤ (3:ℝ)^u * 3^u :=
    (mul_le_mul_of_nonneg_left h₃ hx).trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy hc) hb).trans_eq ?_
  rw [Nat.mul_comm 3 u,pow_mul]
  field_simp

theorem ordered : OrderedInput := by
  intro θ hθ hθ'
  obtain ⟨C,c,n₀,hC,hc,ho⟩ := rates θ hθ hθ'
  refine ⟨C,c,n₀,hC,hc,?_⟩
  intro n d e q hn hed hθn S M L a b h hS he hd hm hcop hh hhc hab hf mu hmu P w hP hw ψ hψ
  obtain ⟨r,k,l,u,K,R,hdec⟩ := ho n d e q hn hed hθn
  have hN : n+q-(d+q)-e = n-d-e := by omega
  have hs : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n+q-(d+q)-e := by
    rw [hN]
    exact hS
  have hne : e ≤ n := by
    have := R.H.degree_lt
    omega
  have hF : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n+q-(d+q) ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n+q-e-q := by
    rw [show n+q-(d+q) = n-d by omega, show n+q-e-q = n-e by omega]
    exact hf
  have joint := R.hSupply S M L a b h hs he (hd.le.trans (Nat.le_add_right _ _))
    hm hcop hh hhc hab (fun x hx => ⟨(hF x hx).1,(hF x hx).2.1,(hF x hx).2.2.1,
      (hF x hx).2.2.2.le.trans (Nat.sub_le _ _)⟩)
  obtain ⟨D⟩ := cover_exists R.H R.hr R.hsmall R.hu R.hdiv hs joint
  have hlen : 2*Window.m (n+q) (d+q) e r ≤ l*(r/10) := by
    apply le_trans _ R.hlen
    unfold Window.m
    omega
  have hs₀ : 3*u ≤ r/2 := by have := R.hsmall; omega
  have hL : L.natDegree = d+q-q := by omega
  have hwt := movingWeighted D R.hK (Nat.le_add_left q d) hP hw R.H R.hr hs hmu
    hψ.1 hψ.2.1 hψ.2.2 he hL hab hhc hF R.hk R.hl hlen hs₀ R.hgain
  have hbd := weighted_bound R.hK hmu hw hψ.2.2 hF
  have hp := R.hK1
  have hA := D.ha
  have hnorm := D.apply_bound R.H hs _ (by positivity : 0 < (K:ℝ)^2) hbd
    (useGain (Nat.cast_nonneg _) (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hA) hwt D.hA R.hcost)
  rw [hN] at hnorm
  exact hnorm.trans hdec

theorem triangleBound : Macro := triangleExponential_of_moving (moving_of_ordered ordered)

theorem remaining_sieve : Task05 ↔ Sieve := by
  rw [remaining, and_iff_right triangleBound]

end Chowla05
