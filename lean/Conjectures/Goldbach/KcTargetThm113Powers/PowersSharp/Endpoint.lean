import Conjectures.Goldbach.KcTargetThm113Powers.Sources.PostgrhRudnevIncidenceAndSumProductFordUpperRough

open Finset
namespace GoldbachPowers113.Endpoint

abbrev State := ℕ × ((ℕ × ℕ) × ℕ)
abbrev label (s : State) := s.2.2
abbrev xcoord (s : State) := s.2.1.1
abbrev ncoord (s : State) := s.2.1.2
abbrev mcoord (s : State) := xcoord s / label s

/-- For a fixed label, a rough endpoint is determined by its two coefficients.
The congruence selects at most one lattice index in the fundamental range. -/
private theorem card_slice (H c : ℕ) (E : Finset State) (M B : Finset ℕ)
    (hs : ∀ s ∈ E, s.1 < H ∧ c = label s ∧ label s ∣ xcoord s ∧
      mcoord s ∈ M ∧ ncoord s ∈ B ∧ H.Coprime (xcoord s) ∧
      s.1*xcoord s ≡ ncoord s [MOD H]) : E.card ≤ M.card*B.card := by
  classical
  let f (s : State) := (mcoord s,ncoord s)
  have hm : ∀ s ∈ E, f s ∈ M ×ˢ B := by
    intro s h; obtain ⟨_,_,_,hm,hn,_⟩ := hs s h; exact mem_product.mpr ⟨hm,hn⟩
  have hi : Set.InjOn f ↑E := by
    rintro ⟨g,⟨x,n⟩,a⟩ hg ⟨t,⟨y,m⟩,b⟩ ht he
    obtain ⟨hg0,ha,had,_,_,hcop,hg'⟩ := hs _ hg
    obtain ⟨ht0,hb,hbd,_,_,_,ht'⟩ := hs _ ht
    change c=a at ha; change c=b at hb
    subst a; subst b
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    change x/c=y/c at he₁; change n=m at he₂
    have hxy : x=y := by
      simpa [Nat.div_mul_cancel had, Nat.div_mul_cancel hbd] using congrArg (· * c) he₁
    subst y; subst m
    change g*x ≡ n [MOD H] at hg'
    change t*x ≡ n [MOD H] at ht'
    have heq := Nat.ModEq.cancel_left_of_coprime hcop
      (by simpa only [mul_comm x] using hg'.trans ht'.symm : x*g ≡ x*t [MOD H])
    obtain rfl := heq.eq_of_lt_of_lt hg0 ht0
    rfl
  simpa using (Finset.card_le_card_of_injOn f hm hi)

/-- Both dyadic coefficients are supported on rough numbers. The right side is
the label reciprocal mass in (10.5) before the common factor κ_J. -/
theorem rough_endpoint_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : ℕ) (U M₁ M₂ z W : ℝ) (E : Finset State)
      (A B labels : Finset ℕ) (f : State → ℂ),
      2 ≤ z → z ≤ 2*M₁ → z ≤ 2*M₂ → 0 ≤ W →
      (∀ m ∈ A, 0 < m ∧ (m:ℝ) ≤ 2*M₁ ∧ ∀ p : ℕ, p.Prime → p ∣ m → z < p) →
      (∀ n ∈ B, 0 < n ∧ (n:ℝ) ≤ 2*M₂ ∧ ∀ p : ℕ, p.Prime → p ∣ n → z < p) →
      (∀ c ∈ labels, 0 < c ∧ M₁ ≤ 16*U/c) →
      (∀ s ∈ E, s.1 < H ∧ label s ∈ labels ∧ label s ∣ xcoord s ∧
        mcoord s ∈ A ∧ ncoord s ∈ B ∧ H.Coprime (xcoord s) ∧
        (s.1*xcoord s ≡ ncoord s [MOD H]) ∧ ‖f s‖ ≤ W) →
      ∑ s ∈ E, ‖f s‖^2 ≤ C*W^2*U*M₂/(Real.log z)^2 * ∑ c ∈ labels, 1/(c:ℝ) := by
  classical
  obtain ⟨K,hK,hrough⟩ := Conjectures.Goldbach.Ford.rough_cofactor_count
  refine ⟨64*K^2, by positivity, ?_⟩
  intro H U M₁ M₂ z W E A B labels f hz h1 h2 hW hA hB hc hs
  have hl := Real.log_pos (by linarith : 1<z)
  have hM₂ : 0≤M₂ := by linarith
  have hA' := hrough A z (2*M₁) hz h1 (fun m hm => ⟨(hA m hm).1,(hA m hm).2.1⟩)
    (fun m hm => (hA m hm).2.2)
  have hB' := hrough B z (2*M₂) hz h2 (fun n hn => ⟨(hB n hn).1,(hB n hn).2.1⟩)
    (fun n hn => (hB n hn).2.2)
  rw [← sum_fiberwise_of_maps_to (fun s hs' => (hs s hs').2.1) (fun s => ‖f s‖^2)]
  rw [mul_sum]
  apply sum_le_sum
  intro c hcl
  let S := E.filter (fun s => label s = c)
  have hslice := card_slice H c S A B (by
    intro s h
    obtain ⟨hm,he⟩ := mem_filter.mp h
    obtain ⟨hg,_,hd,ha,hb,hcop,hg',_⟩ := hs s hm
    exact ⟨hg,he.symm,hd,ha,hb,hcop,hg'⟩)
  have hcard : (S.card:ℝ) ≤ (A.card:ℝ)*(B.card:ℝ) := by exact_mod_cast hslice
  have hM := (hc c hcl).2
  calc
    ∑ s ∈ S, ‖f s‖^2 ≤ ∑ _s ∈ S, W^2 := by
      apply sum_le_sum; intro s h
      exact pow_le_pow_left₀ (norm_nonneg _) (hs s (mem_filter.mp h).1).2.2.2.2.2.2.2 2
    _ = (S.card:ℝ)*W^2 := by simp
    _ ≤ ((K*(2*M₁)/Real.log z)*(K*(2*M₂)/Real.log z))*W^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact hcard.trans (mul_le_mul hA' hB' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hA'))
    _ ≤ ((K*(2*(16*U/c))/Real.log z)*(K*(2*M₂)/Real.log z))*W^2 := by gcongr
    _ = _ := by ring

private def dyadicLabels (j Y : ℕ) (labels : Finset ℕ) : Finset ℕ :=
  labels.filter (fun c => 2^j*Y ≤ 2*c ∧ c ≤ 16*(2^j*Y))

noncomputable section
open Classical

def fiber (N D Y M B g : ℕ) (tag : ℕ → Prop) : Finset ((ℕ × ℕ) × ℕ) :=
  let box := Icc (D*Y*M) (16*D*Y*M) ×ˢ Icc B (2*B)
  (box.filter fun v => (N:ℤ) ∣ (v.2:ℤ) - (g:ℤ)*(v.1:ℤ) ∧
    Int.gcd (v.1:ℤ) (((v.2:ℤ) - (g:ℤ)*(v.1:ℤ))/(N:ℤ)) = 1).biUnion fun v =>
    (v.1.divisors.filter (fun c => c ≤ 8*D*Y ∧ tag c)).image (fun c => (v,c))

def endpointWeight (A B : Finset ℕ) (α β : ℕ → ℂ) (s : (ℕ × ℕ) × ℕ) : ℂ :=
  if s.1.1/s.2 ∈ A ∧ s.1.2 ∈ B then α (s.1.1/s.2) * β s.1.2 else 0

/-- The endpoint vector for the concrete primitive lattices in §5 and §7.
Its mass at scale D is localized to DY/2 ≤ c ≤ 8DY. -/
theorem fiber_endpoint_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (N D Y M B : ℕ) (z W : ℝ) (tag : ℕ → Prop)
      (A T : Finset ℕ) (α β : ℕ → ℂ),
      0 < M → 2 ≤ z → z ≤ 2*(M:ℝ) → z ≤ 2*(B:ℝ) → 0 ≤ W →
      (∀ m ∈ A, 0 < m ∧ m ≤ 2*M ∧ N.Coprime m ∧
        ∀ p : ℕ, p.Prime → p ∣ m → z < p) →
      (∀ n ∈ T, 0 < n ∧ n ≤ 2*B) →
      (∀ n ∈ T, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → z < p) →
      (∀ c, tag c → N.Coprime c) →
      (∀ m ∈ A, ∀ n ∈ T, ‖α m * β n‖ ≤ W) →
      ∑ g ∈ range N, ∑ s ∈ fiber N D Y M B g tag, ‖endpointWeight A T α β s‖^2 ≤
        C * W^2 * (D*Y*M:ℕ) * B / (Real.log z)^2 *
          ∑ c ∈ (Icc 1 (8*D*Y)).filter (fun c => tag c ∧ D*Y ≤ 2*c), 1/(c:ℝ) := by
  obtain ⟨C,hC,h⟩ := rough_endpoint_energy
  refine ⟨C,hC,?_⟩
  intro N D Y M B z W tag A T α β hM hz hMz hBz hW hA hT hβ htag hsize
  let S := (range N).biUnion (fun g => (fiber N D Y M B g tag).image (Prod.mk g))
  let f (s : State) := endpointWeight A T α β s.2
  let E := S.filter (fun s => f s ≠ 0)
  let labels := (Icc 1 (8*D*Y)).filter (fun c => tag c ∧ D*Y ≤ 2*c)
  let T' := T.filter (fun n => β n ≠ 0)
  have hsums : (∑ g ∈ range N, ∑ s ∈ fiber N D Y M B g tag, ‖endpointWeight A T α β s‖^2) =
      ∑ s ∈ E, ‖f s‖^2 := by
    have hcut : (∑ s ∈ E, ‖f s‖^2) = ∑ s ∈ S, ‖f s‖^2 := by
      apply sum_subset (filter_subset ..)
      intro s hs hs'
      have hz : f s = 0 := by by_contra hn; exact hs' (mem_filter.mpr ⟨hs,hn⟩)
      simp [hz]
    rw [hcut]
    dsimp only [S]
    rw [sum_biUnion (fun g _ t _ hgt => disjoint_left.mpr (by
      intro s hs ht; obtain ⟨u,_,rfl⟩ := mem_image.mp hs
      obtain ⟨v,_,he⟩ := mem_image.mp ht
      exact hgt (congrArg Prod.fst he).symm))]
    apply sum_congr rfl
    intro g _
    rw [sum_image (fun a _ b _ he => (Prod.mk.inj he).2)]
  rw [hsums]
  apply h N (D*Y*M:ℕ) M B z W E A T' labels f hz hMz hBz hW
  · intro m hm
    exact ⟨(hA m hm).1, by exact_mod_cast (hA m hm).2.1, (hA m hm).2.2.2⟩
  · intro n hn
    obtain ⟨hn,hne⟩ := mem_filter.mp hn
    exact ⟨(hT n hn).1, by exact_mod_cast (hT n hn).2, hβ n hn hne⟩
  · intro c hc
    obtain ⟨hcc,_,_⟩ := mem_filter.mp hc
    have hp := (mem_Icc.mp hcc).1
    refine ⟨hp, (le_div_iff₀ (by exact_mod_cast hp : 0 < (c:ℝ))).2 ?_⟩
    have hu := Nat.mul_le_mul_right M (mem_Icc.mp hcc).2
    push_cast
    exact_mod_cast (by nlinarith : M*c ≤ 16*(D*Y*M))
  · rintro ⟨g,⟨x,n⟩,c⟩ hs
    obtain ⟨hS,hne⟩ := mem_filter.mp hs
    obtain ⟨t,ht,hm⟩ := mem_biUnion.mp hS
    obtain ⟨s,hs,he⟩ := mem_image.mp hm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨v,hv,hs⟩ := mem_biUnion.mp hs
    obtain ⟨l,hl,he⟩ := mem_image.mp hs
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨hbox,hdiv,_⟩ := mem_filter.mp hv
    obtain ⟨hxl,_⟩ := mem_product.mp hbox
    obtain ⟨hd,hhi,htag'⟩ := mem_filter.mp hl
    have hpos := Nat.pos_of_mem_divisors hd
    have hld := (Nat.mem_divisors.mp hd).1
    have hf : x/l ∈ A ∧ n ∈ T := by
      by_contra hh
      exact hne (by simp [f,endpointWeight,hh])
    have heq := Nat.div_mul_cancel hld
    change x/l*l = x at heq
    have hxlow := (mem_Icc.mp hxl).1
    have hm := (hA _ hf.1).2.1
    have hdy : D*Y ≤ 2*l := by
      have hmul : D*Y*M ≤ 2*l*M := calc
           D*Y*M ≤ x := hxlow
           _ = x/l*l := heq.symm
           _ ≤ (2*M)*l := Nat.mul_le_mul_right _ hm
           _ = 2*l*M := by ring
      exact le_of_not_gt (fun hgt => (Nat.mul_lt_mul_of_pos_right hgt hM).not_ge hmul)
    have hbn : β n ≠ 0 := by intro hb; exact hne (by simp [f,endpointWeight,hf,hb])
    have hco : N.Coprime x := by
      rw [← heq]
      exact ((hA _ hf.1).2.2.1).mul_right (htag _ htag')
    refine ⟨mem_range.mp ht,mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,hhi⟩,htag',hdy⟩,
      hld,hf.1,mem_filter.mpr ⟨hf.2,hbn⟩,hco,?_,?_⟩
    · apply Int.natCast_modEq_iff.mp
      apply Int.modEq_iff_dvd.mpr
      simpa using hdiv
    · simpa [f,endpointWeight,hf] using hsize _ hf.1 _ hf.2

end

private theorem dyadic_multiplicity (J : Finset ℕ) (Y c : ℕ) (hY : 0<Y) :
    ((J.filter (fun j => 2^j*Y ≤ 2*c ∧ c ≤ 16*(2^j*Y))).card) ≤ 6 := by
  classical
  let A := J.filter (fun j => 2^j*Y ≤ 2*c ∧ c ≤ 16*(2^j*Y))
  change A.card ≤ 6
  by_cases hA : A.Nonempty
  · let b := A.min' hA
    have hb : b ∈ A := A.min'_mem hA
    have hlow := (mem_filter.mp hb).2.2
    have hs : A ⊆ Icc b (b+5) := by
      intro j hj
      refine mem_Icc.mpr ⟨A.min'_le _ hj,?_⟩
      by_contra! h
      have hgap : b+6 ≤ j := by omega
      have hd := Nat.pow_le_pow_right (by decide : 0 < 2) hgap
      have ht := (Nat.mul_le_mul_right Y hd).trans (mem_filter.mp hj).2.1
      rw [pow_add] at ht
      have hx : 0 < 2^b*Y := by positivity
      norm_num at ht
      nlinarith only [ht, hlow, hx]
    have hc := card_le_card hs
    rw [Nat.card_Icc] at hc
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hA]

/-- The sixfold overlap of all dyadic label windows, the second part of (10.5). -/
theorem sum_dyadic_mass_le (J labels : Finset ℕ) (Y : ℕ) (hY : 0 < Y) (w : ℕ → ℝ)
    (hw : ∀ c ∈ labels, 0 ≤ w c) :
    (∑ j ∈ J, ∑ c ∈ dyadicLabels j Y labels, w c) ≤ 6 * ∑ c ∈ labels, w c := by
  classical
  simp only [dyadicLabels, sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro c hc
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast dyadic_multiplicity J Y c hY) (hw c hc)

end GoldbachPowers113.Endpoint
