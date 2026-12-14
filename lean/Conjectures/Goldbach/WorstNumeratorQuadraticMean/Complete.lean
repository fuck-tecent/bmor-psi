import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Spectrum
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.SampleTable

/-! Completing the first product in FareyMax, section 5. Witnesses are
drawn from the original table, independently of the row of the record. -/

namespace Worst23.Complete

open Finset WnqmGoldbach19.Sample

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev GridRecord := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def Valid (D H : ℕ) (T : Finset ℕ) : GridRecord → Prop
  | (x,y,z,a,b,f) => x ∈ T ∧ y ∈ T ∧ z ∈ T ∧
    a ∈ Icc 1 H ∧ b ∈ Icc 1 H ∧ f ∈ Icc 1 H ∧
    ‖a • grid D x - b • grid D y - f • grid D z‖ ≤ 3*(H:ℝ)/D

variable {D H J L τ : ℕ} {Q S T : Finset ℕ} {R : Finset GridRecord}
  {θ : ℕ → (AddCircle (1:ℝ))} {W : ℝ}

private theorem scaled_error (hd : 0 < D) {a : ℕ} (ha : a ≤ H) (t : (AddCircle (1:ℝ))) :
    ‖a • t - a • grid D (cell D t)‖ ≤ (H:ℝ)/D := by
  have hp : 0 < (D:ℝ) := by positivity
  have hm : (cell D t:ℝ)/D ∈ Set.Ico 0 (0+1:ℝ) := by
    rw [zero_add]
    exact ⟨by positivity, (div_lt_one hp).mpr (Nat.cast_lt.mpr (cell_lt hd t))⟩
  have he : cell D (grid D (cell D t)) = cell D t := by
    unfold grid
    rw [cell, AddCircle.equivIco_coe_of_mem hm, mul_div_cancel₀ _ hp.ne', Nat.floor_natCast]
  rw [← smul_sub]
  apply norm_nsmul_le.trans
  exact (mul_le_mul (Nat.cast_le.mpr ha) (cell_close hd he.symm).le
    (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)

/-- Equation (10) gives the required grid relation with one error per leg. -/
theorem valid_of_eq (hd : 0 < D) (w : (AddCircle (1:ℝ))) {s t u a b f : ℕ}
    (hx : cell D (s • w) ∈ T) (hy : cell D (t • w) ∈ T) (hz : cell D (u • w) ∈ T)
    (ha : a ∈ Icc 1 H) (hb : b ∈ Icc 1 H) (hf : f ∈ Icc 1 H)
    (he : a*s = b*t + f*u) :
    Valid D H T (cell D (s • w), cell D (t • w), cell D (u • w), a, b, f) := by
  refine ⟨hx,hy,hz,ha,hb,hf,?_⟩
  have h : a • s • w = b • t • w + f • u • w := by
    rw [← mul_smul, he, add_smul, mul_smul, mul_smul]
  have h₁ := scaled_error hd (mem_Icc.mp ha).2 (s • w)
  rw [norm_sub_rev] at h₁
  calc
    _ = ‖(a • grid D (cell D (s • w)) - a • s • w) +
        (b • t • w - b • grid D (cell D (t • w))) +
        (f • u • w - f • grid D (cell D (u • w)))‖ := by rw [h]; congr 1; abel
    _ ≤ (H:ℝ)/D + H/D + H/D := (norm_add_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add h₁ (scaled_error hd (mem_Icc.mp hb).2 _)))
      (scaled_error hd (mem_Icc.mp hf).2 _))
    _ = _ := by ring

private abbrev Hit := Σ _ : GridRecord, ℕ × ℕ
private abbrev Entry := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

private def project : Hit → Entry
  | ⟨(_,y,z,a,b,f), (i,s)⟩ => ((i,a*s),(b,y),(f,z))

private def factors : Hit → ℕ × ℕ
  | ⟨(_,_,_,a,_,_), (_,s)⟩ => (a,s)

/-- Once the test entry and the factorization are fixed, `i,s` recover
the first cell. There is no multiplicity charge for the other two cells. -/
private theorem fibre_card {E : Finset Hit}
    (hx : ∀ p ∈ E, cell D (p.2.2 • θ p.2.1) = p.1.1) (w : Entry) (hw : 0 < w.1.2) :
    (E.filter fun p => project p = w).card ≤ w.1.2.divisors.card := by
  calc
    _ ≤ w.1.2.divisorsAntidiagonal.card := by
      apply card_le_card_of_injOn factors
      · intro p hp
        exact Nat.mem_divisorsAntidiagonal.mpr
          ⟨congrArg (fun q : Entry => q.1.2) (mem_filter.mp hp).2, hw.ne'⟩
      · intro p hp q hq hpq
        have he := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
        have h₁ := hx p (mem_filter.mp hp).1
        have h₂ := hx q (mem_filter.mp hq).1
        rcases p with ⟨⟨x,y,z,a,b,f⟩,i,s⟩
        rcases q with ⟨⟨x',y',z',a',b',f'⟩,i',s'⟩
        simp only [project, factors, Prod.mk.injEq] at he hpq
        rcases hpq with ⟨rfl,rfl⟩
        rcases he with ⟨⟨rfl,_⟩,⟨rfl,rfl⟩,rfl,rfl⟩
        rw [show x = x' from h₁.symm.trans h₂]
    _ = _ := by rw [← Nat.map_div_right_divisors, card_map]

/-- Complete `a*s` to the whole interval `[0,J)`, keeping the right-hand
factors as labelled copies. Only the products that occur need be positive. -/
theorem complete_test (hd : 0 < D) (hwidth : 4*(H:ℝ)/D ≤ 1/W)
    (hs : ∀ s ∈ S, 0 < s) (hj : ∀ a ∈ Icc 1 H, ∀ s ∈ S, a*s < J)
    (htau : ∀ j ∈ (range J).erase 0, j.divisors.card ≤ τ)
    (hr : ∀ r ∈ R, Valid D H T r)
    (hl : ∀ x ∈ T, L ≤ ((Q ×ˢ S).filter fun p => cell D (p.2 • θ p.1) = x).card) :
    L * R.card ≤ τ * test (Q ×ˢ range J) (leg θ) (Icc 1 H ×ˢ T) (dilate D) W := by
  let E : Finset Hit := R.sigma fun r => (Q ×ˢ S).filter fun p => cell D (p.2 • θ p.1) = r.1
  have hx (p) (hp : p ∈ E) : cell D (p.2.2 • θ p.2.1) = p.1.1 :=
    (mem_filter.mp (mem_sigma.mp hp).2).2
  have hlow : L * R.card ≤ E.card := by
    unfold E
    rw [mul_comm, ← Nat.nsmul_eq_mul, ← sum_const, card_sigma]
    apply sum_le_sum
    rintro ⟨x,y,z,a,b,f⟩ h
    exact hl x (hr _ h).1
  have hj' (w) (hw : w ∈ E.image project) : w.1.2 ∈ (range J).erase 0 := by
    obtain ⟨⟨⟨x,y,z,a,b,f⟩,i,s⟩,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨hr',hp'⟩ := mem_sigma.mp hp
    obtain ⟨_,_,_,ha,_,_,_⟩ := hr _ hr'
    have hs' := (mem_product.mp (mem_filter.mp hp').1).2
    exact mem_erase.mpr ⟨(Nat.mul_pos (mem_Icc.mp ha).1 (hs s hs')).ne',
      mem_range.mpr (hj a ha s hs')⟩
  have hupper : (E.image project).card ≤
      test (Q ×ˢ range J) (leg θ) (Icc 1 H ×ˢ T) (dilate D) W := by
    apply card_le_card
    intro w hw
    have hm := (mem_erase.mp (hj' w hw)).2
    obtain ⟨⟨⟨x,y,z,a,b,f⟩,i,s⟩,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨hr',hp'⟩ := mem_sigma.mp hp
    obtain ⟨_,hy,hz,ha,hb,hf,hg⟩ := hr _ hr'
    obtain ⟨his,he⟩ := mem_filter.mp hp'
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨(mem_product.mp his).1,hm⟩,
      mem_product.mpr ⟨mem_product.mpr ⟨hb,hy⟩,mem_product.mpr ⟨hf,hz⟩⟩⟩,?_⟩
    change cell D (s • θ i) = x at he
    have herr := scaled_error hd (mem_Icc.mp ha).2 (s • θ i)
    rw [he] at herr
    change ‖(a*s) • θ i - b • grid D y - f • grid D z‖ ≤ 1/W
    calc
      _ = ‖(a • s • θ i - a • grid D x) +
          (a • grid D x - b • grid D y - f • grid D z)‖ := by rw [mul_smul]; congr 1; abel
      _ ≤ (H:ℝ)/D + 3*H/D := (norm_add_le ..).trans (add_le_add herr hg)
      _ = 4*(H:ℝ)/D := by ring
      _ ≤ _ := hwidth
  calc
    _ ≤ E.card := hlow
    _ = ∑ w ∈ E.image project, (E.filter fun p => project p = w).card :=
      card_eq_sum_card_fiberwise (f := project) (fun _ hp => mem_image_of_mem _ hp)
    _ ≤ ∑ _w ∈ E.image project, τ := by
      refine sum_le_sum fun w hw => ?_
      have hjw := hj' w hw
      exact (fibre_card hx w (Nat.pos_of_ne_zero (mem_erase.mp hjw).1)).trans (htau _ hjw)
    _ = τ * (E.image project).card := by rw [sum_const,Nat.nsmul_eq_mul,mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hupper

private theorem frequency {K : ℕ} (hw : 0 < W) (hk : K = ⌈W/16⌉₊) (hd : 0 < D)
    (hwidth : 4*(H:ℝ)/D ≤ 1/W) :
    ∀ d ∈ (range K).erase 0, ∀ r ∈ Icc 1 H, 0 < d*r ∧ d*r < D := by
  intro d hd' r hr
  obtain ⟨hd0,hdk⟩ := mem_erase.mp hd'
  obtain ⟨hr0,hrH⟩ := mem_Icc.mp hr
  refine ⟨Nat.mul_pos (Nat.pos_of_ne_zero hd0) hr0, ?_⟩
  rw [hk,mem_range] at hdk
  have hlt : (d:ℝ) < W := (Nat.lt_ceil.mp hdk).trans (by linarith only [hw])
  have hprod := (div_le_div_iff₀ (by positivity) hw).mp hwidth
  have hle : (r:ℝ) ≤ 4*H := (Nat.cast_le.mpr hrH).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))
  have hbound : (d:ℝ)*r < D := calc
    _ < W*r := mul_lt_mul_of_pos_right hlt (Nat.cast_pos.mpr hr0)
    _ ≤ W*(4*H) := mul_le_mul_of_nonneg_left hle hw.le
    _ ≤ D := by linarith only [hprod]
  exact_mod_cast hbound

/-- The finite upper bound in (15), before absorbing the kernel length,
the dyadic factor and the two separate divisor bounds. -/
theorem complete_original_grid {K b : ℕ} {M σ : ℝ}
    (hw : 0 < W) (hk : K = ⌈W/16⌉₊) (hd : 0 < D) (ht : T ⊆ range D)
    (hwidth : 4*(H:ℝ)/D ≤ 1/W)
    (hs : ∀ s ∈ S, 0 < s) (hj : ∀ a ∈ Icc 1 H, ∀ s ∈ S, a*s < 2^b)
    (htau : ∀ j ∈ (range (2^b)).erase 0, j.divisors.card ≤ τ)
    (hr : ∀ r ∈ R, Valid D H T r)
    (hl : ∀ x ∈ T, L ≤ ((Q ×ˢ S).filter fun p => cell D (p.2 • θ p.1) = x).card)
    (hsigma : ∀ t ∈ (range D).erase 0, (t.divisors.card:ℝ) ≤ σ) (hsigma0 : 0 ≤ σ)
    (hn : (Q.card:ℝ) ≤ M)
    (hf : ∀ d ∈ (range K).erase 0, ∀ i < b,
      ((Q.filter fun q => ‖d • θ q‖ ≤ 1/(2:ℝ)^i).card:ℝ) * 2^i ≤ M) :
    (K:ℝ) * ((L:ℝ) * R.card) ≤ (τ:ℝ) * (4 *
      ((Q.card:ℝ) * 2^b * ((H:ℝ) * T.card)^2 +
        2*((b+1:ℝ)*M) * ((H:ℝ) * (σ * ((D:ℝ) * T.card))))) := by
  have htest : (L:ℝ) * R.card ≤ (τ:ℝ) *
      test (Q ×ˢ range (2^b)) (leg θ) (Icc 1 H ×ˢ T) (dilate D) W := by
    exact_mod_cast complete_test hd hwidth hs hj htau hr hl
  have hspec := original_grid θ b hw hk hd ht (frequency hw hk hd hwidth) hsigma hsigma0 hn hf
  rw [show (Icc 1 H).card = H by simp] at hspec
  apply (mul_le_mul_of_nonneg_left htest (Nat.cast_nonneg K)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hspec (Nat.cast_nonneg τ)


end Worst23.Complete
