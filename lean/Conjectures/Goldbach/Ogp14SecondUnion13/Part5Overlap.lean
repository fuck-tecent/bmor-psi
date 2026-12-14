import Conjectures.Goldbach.Ogp14SecondUnion13.Part5Defs

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open Finset Real Filter SieveIndex
open scoped Classical
noncomputable section
namespace SecondUnion.Geometry

def intVectors (A : Finset ℤ) : Submodule ℤ (Fin 6 → ℤ) :=
  Submodule.span ℤ (Set.range (fun j : Fin A.card => fun i : Fin 6 =>
    (A.equivFin.symm j).val^i.val))

lemma integral_multiple (A : Finset ℤ) (v : Fin 6 → ℚ) (hv : v ∈ vectors A) :
    ∃ n : ℕ, 0 < n ∧ ∃ a ∈ intVectors A, ∀ i, (a i : ℚ) = n * v i := by
  unfold vectors at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    refine ⟨1,one_pos,_,Submodule.subset_span ⟨j,rfl⟩,?_⟩
    intro i
    simp
  | zero => exact ⟨1,one_pos,0,Submodule.zero_mem _,by simp⟩
  | add x y hx hy hx' hy' =>
    obtain ⟨m,hm,a,ha,he⟩ := hx'
    obtain ⟨n,hn,b,hb,hf⟩ := hy'
    refine ⟨m*n,by positivity,(n:ℤ) • a + (m:ℤ) • b,
      (intVectors A).add_mem ((intVectors A).smul_mem _ ha) ((intVectors A).smul_mem _ hb),?_⟩
    intro i
    simp [he,hf]
    ring
  | smul c x hx hx' =>
    obtain ⟨n,hn,a,ha,he⟩ := hx'
    refine ⟨c.den*n,Nat.mul_pos c.den_pos hn,c.num • a,(intVectors A).smul_mem _ ha,?_⟩
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, he, Nat.cast_mul,
      ← Rat.den_mul_eq_num]
    ring

lemma common_multiple (A B : Finset ℤ) (v : ↥(vectors A ⊓ vectors B)) :
    ∃ n : ℕ, 0 < n ∧ ∃ a ∈ intVectors A ⊓ intVectors B,
      ∀ i, (a i : ℚ) = n * v.val i := by
  obtain ⟨m,hm,a,ha,he⟩ := integral_multiple A _ v.property.1
  obtain ⟨n,hn,b,hb,hf⟩ := integral_multiple B _ v.property.2
  have eq : (n:ℤ) • a = (m:ℤ) • b := by
    funext i
    apply Int.cast_injective (α := ℚ)
    simp [he,hf]
    ring
  refine ⟨n*m,by positivity,(n:ℤ) • a,
    ⟨(intVectors A).smul_mem _ ha,by rw [eq]; exact (intVectors B).smul_mem _ hb⟩,?_⟩
  intro i
  simp [he, mul_assoc]

lemma common_basis (A B : Finset ℤ)
    (h : 3 ≤ Module.finrank ℚ ↥(vectors A ⊓ vectors B)) :
    ∃ a : Fin 3 → Fin 6 → ℤ, (∀ j, a j ∈ intVectors A ⊓ intVectors B) ∧
      LinearIndependent ℤ a := by
  let U := vectors A ⊓ vectors B
  let e := Fin.castLEEmb h
  let v := (Module.finBasis ℚ U) ∘ e
  have hv : LinearIndependent ℚ (U.subtype ∘ v) :=
    ((Module.finBasis ℚ U).linearIndependent.comp e e.injective).map' _
      (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  choose n hn a ha he using fun j => common_multiple A B (v j)
  refine ⟨a,ha,Fintype.linearIndependent_iff.mpr fun g hg j => ?_⟩
  have hz : ∑ k, ((g k : ℚ) * n k) • (U.subtype ∘ v) k = 0 := by
    funext i
    have hi := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    have hi' := congrArg (Int.cast : ℤ → ℚ) hi
    simp only [Int.cast_sum, Int.cast_mul, he, Int.cast_zero, ← mul_assoc] at hi'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply, Submodule.subtype_apply]
    exact hi'
  have hne : (n j : ℚ) ≠ 0 := by exact_mod_cast (hn j).ne'
  exact_mod_cast (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hv _ hz j)).resolve_right hne

variable {G : Type} [AddCommGroup G]

def triple (a : Fin 3 → Fin 6 → ℤ) (V : Fin 6 → G) := fun j => comb V (a j)

lemma triple_indep (P : Fin 6 → E.Point) (hi : Independent P)
    (a : Fin 3 → Fin 6 → ℤ) (ha : LinearIndependent ℤ a) :
    ∀ b : Fin 3 → ℤ, (∑ j, b j • triple a P j) = 0 → ∀ j, b j = 0 := by
  intro b hb
  apply Fintype.linearIndependent_iff.mp ha
  have hc : comb P (∑ j, b j • a j) = 0 := by
    rw [map_sum]
    simpa only [map_zsmul, triple] using hb
  exact funext (hi _ hc)

lemma triple_index (V : Fin 6 → G) (a : Fin 3 → Fin 6 → ℤ)
    (A : Finset ℤ) (ha : ∀ j, a j ∈ intVectors A) (l : ℕ) [Fact l.Prime]
    (hl : vanishes V l A) : l ∣ (comb (triple a V)).range.index := by
  obtain ⟨f,hf,hz⟩ := hl
  have inc : intVectors A ≤ AddSubgroup.toIntSubmodule (f.comp (comb V)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hz _ (A.equivFin.symm j).property
  have hle : (comb (triple a V)).range ≤ f.ker := by
    rintro _ ⟨b,rfl⟩
    change f (∑ j, b j • triple a V j) = 0
    have hz' (j) : f (triple a V j) = 0 := inc (ha j)
    simp only [map_sum, map_zsmul,hz', smul_zero,sum_const_zero]
  have hd := AddSubgroup.index_dvd_of_le hle
  rwa [AddSubgroup.index_ker, f.range_eq_top_of_surjective hf.1,
    AddSubgroup.card_top, Nat.card_eq_fintype_card, ZMod.card] at hd

lemma log_power (n : ℕ) (c d : ℝ) (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, c * (log X)^n ≤ (X:ℝ)^d := by
  have hg := ((tendsto_exp_mul_div_rpow_atTop (n:ℝ) d hd).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually (eventually_ge_atTop c)
  filter_upwards [hg,eventually_ge_atTop 2] with X hx hX
  have h : (1:ℝ) < X := by exact_mod_cast hX
  have h0 : (0:ℝ) < X := by linarith
  have hlog := log_pos h
  simp only [Function.comp_apply,Real.rpow_natCast] at hx
  rw [rpow_def_of_pos h0, mul_comm (log _)]
  exact (le_div_iff₀ (by positivity)).mp hx

-- The relaxed index threshold X^(9/20) gives the height exponent
-- (1 - 9/20) * (1 + 2/3) = 11/12, leaving room for the log weight.
lemma two_large :
    ∀ᶠ X : ℕ in atTop, ∀ l m : ℕ, cutoff X < l → cutoff X < m →
      (X:ℝ)^((9:ℝ)/20) < (l:ℝ) * m := by
  filter_upwards [log_power 2 1 (1/40) (by norm_num),eventually_ge_atTop 2] with X hg hX
  have h : (1:ℝ) < X := by exact_mod_cast hX
  have h0 : (0:ℝ) < X := by linarith
  have hlog := log_pos h
  rw [one_mul] at hg
  have low (l : ℕ) (hl : cutoff X < l) : (X:ℝ)^((9:ℝ)/40) < l := by
    refine lt_of_le_of_lt ?_ (Nat.lt_of_floor_lt hl)
    apply (le_div_iff₀ (by positivity)).mpr
    refine (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (X:ℝ)^((9:ℝ)/40))).trans_eq ?_
    rw [← rpow_add h0]
    norm_num
  intro l m hl hm
  rw [show (9:ℝ)/20 = 9/40 + 9/40 by norm_num,rpow_add h0]
  exact mul_lt_mul (low l hl) (low m hm).le (by positivity)
    (by exact_mod_cast Nat.zero_le l)

def doubleLoss (P : Fin 6 → E.Point) (A B : Finset ℤ) (X p : ℕ) : Prop :=
  ∃ hp : p.Prime, let : Fact p.Prime := ⟨hp⟩
    (red p).Δ ≠ 0 ∧ ∃ V : Fin 6 → Pt p, (∀ i, reduces (P i) (V i)) ∧
    ∃ l ∈ large (Pt p) (cutoff X), ∃ m ∈ large (Pt p) (cutoff X), l ≠ m ∧
    3 ≤ Module.finrank ℚ ↥(vectors A ⊓ vectors B) ∧ vanishes V l A ∧ vanishes V m B

lemma transfer_triple (P : Fin 6 → E.Point) (A B : Finset ℤ) (a : Fin 3 → Fin 6 → ℤ)
    (ha : ∀ j, a j ∈ intVectors A ⊓ intVectors B) (H : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ p ∈ window H X, doubleLoss P A B X p →
      SieveIndex.exceptional (W := W) (triple a P) ((X:ℝ)^((9:ℝ)/20)) p := by
  let N := univ.sup fun j => univ.sup fun i => (a j i).natAbs
  let bad := Tail.forbidden (W := W) P N
  have hg := tendsto_natCast_atTop_atTop.atTop_div_const (exp_pos H)
  filter_upwards [hg.eventually (eventually_gt_atTop ((bad.sup id : ℕ) : ℝ)),two_large]
    with X hx hbig
  rintro p hp ⟨prime,hd,V,hV,l,hl,m,hm,hne,_,hA,hB⟩
  let : Fact p.Prime := ⟨prime⟩
  let := ptFinite p
  have hbad : p ∉ bad := by
    intro h
    have h1 : p ≤ bad.sup id := le_sup (f := id) h
    exact (lt_trans hx (mem_filter.mp hp).2).not_ge (by exact_mod_cast h1)
  refine ⟨prime,hd,triple a V,fun j => link_reduction
    (Tail.links_box (W := W) P (Q := V) hV hbad (a j) fun i => ?_),?_⟩
  · exact (le_sup (f := fun i => (a j i).natAbs) (mem_univ i)).trans
      (le_sup (f := fun j => univ.sup fun i => (a j i).natAbs) (mem_univ j))
  have hp₁ := (Nat.mem_primeFactors.mp (mem_filter.mp hl).1).1
  have hp₂ := (Nat.mem_primeFactors.mp (mem_filter.mp hm).1).1
  let : Fact l.Prime := ⟨hp₁⟩
  let : Fact m.Prime := ⟨hp₂⟩
  have hdiv := ((Nat.coprime_primes hp₁ hp₂).mpr hne).mul_dvd_of_dvd_of_dvd
    (triple_index V a A (fun j => (ha j).1) l hA)
    (triple_index V a B (fun j => (ha j).2) m hB)
  have hpos : 0 < (comb (triple a V)).range.index := by
    rw [AddSubgroup.index_eq_card]
    exact Nat.card_pos
  exact (hbig l m (mem_filter.mp hl).2 (mem_filter.mp hm).2).trans_le
    (by exact_mod_cast Nat.le_of_dvd hpos hdiv)

lemma height_cost (H C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      C * ((X:ℝ) / (X:ℝ)^((9:ℝ)/20))^(1+2/(↑(3:ℕ):ℝ)) * (exp H * log X / X) ≤ ε := by
  filter_upwards [log_power 1 (C * exp H / ε) (1/12) (by norm_num),
    eventually_ge_atTop 2] with X hg hX
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hpow : (X:ℝ) / (X:ℝ)^((9:ℝ)/20) = (X:ℝ)^((11:ℝ)/20) := by
    rw [show (11:ℝ)/20 = 1-9/20 by norm_num,Real.rpow_sub hx,Real.rpow_one]
  rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hε] at hg
  rw [hpow, ← Real.rpow_mul hx.le]
  have he : (X:ℝ)^((11:ℝ)/20*(1+2/(↑(3:ℕ):ℝ))) * (X:ℝ)^((1:ℝ)/12) = X := by
    rw [← Real.rpow_add hx]
    norm_num
  rw [← mul_div_assoc,div_le_iff₀ hx]
  calc
    _ = (X:ℝ)^((11:ℝ)/20*(1+2/(↑(3:ℕ):ℝ))) * (C * exp H * log X) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq
      (by rw [← mul_assoc,he,mul_comm])

lemma fixed_cost (P : Fin 6 → E.Point) (hi : Independent P)
    (A B : Finset ℤ) (H ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, mass H X (doubleLoss P A B X) ≤ ε := by
  by_cases hr : 3 ≤ Module.finrank ℚ ↥(vectors A ⊓ vectors B)
  · obtain ⟨a,ha,hlin⟩ := common_basis A B hr
    let : (FiniteLevel.Curve W).IsElliptic := by
      refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
      norm_num [FiniteLevel.Curve, WeierstrassCurve.map_Δ, W, WeierstrassCurve.Δ,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    obtain ⟨C,_,ht⟩ := Tail.tail (W := W) (triple a P) (by decide) (triple_indep P hi a hlin)
    filter_upwards [transfer_triple P A B a ha H,height_cost H C ε hε,eventually_ge_atTop 2]
      with X hu hc hX
    let Z := (X:ℝ)^((9:ℝ)/20)
    have h : (1:ℝ) < X := by exact_mod_cast hX
    have h0 : (0:ℝ) < X := by linarith
    have hlog := log_pos h
    have hZ : Z ≤ 3 * X := by
      have hz := rpow_le_rpow_of_exponent_le h.le (show (9:ℝ)/20 ≤ 1 by norm_num)
      rw [rpow_one] at hz
      unfold Z
      linarith
    specialize ht X Z (by unfold Z; positivity) hZ
    rw [SieveIndex.count,Nat.floor_natCast] at ht
    let f := SieveIndex.exceptional (W := W) (triple a P) Z
    have hsub : mass H X (doubleLoss P A B X) ≤ mass H X f := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hp,hg⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨hp,hu p hp hg⟩
      · exact fun p hp _ => wpos (mem_filter.mp hp).1
    exact hsub.trans ((weight_count H X hX f).trans
      ((mul_le_mul_of_nonneg_right ht (by positivity)).trans hc))
  · refine Eventually.of_forall fun X => ?_
    have hnone (p) : ¬ doubleLoss P A B X p := by
      rintro ⟨_,_,_,_,_,_,_,_,_,hr',_⟩
      exact hr hr'
    simpa [mass,hnone] using hε.le

theorem overlap_bound (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P)
    (T : Finset ℤ) (hT : T.card = 13) (H : ℝ) (hH : 0 < H) :
    ∀ᶠ X : ℕ in atTop, mass H X (overlap P T X) ≤ 0.001 * H := by
  -- The argument works uniformly in the coordinates and the size of T.
  have _ := And.intro hP hT
  let s := T.powerset ×ˢ T.powerset
  have hn : 0 < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (show s.Nonempty from ⟨(T,T),by simp [s]⟩)
  let ε := 0.001 * H / s.card
  have he : 0 < ε := by unfold ε; positivity
  have ht : ∀ᶠ X : ℕ in atTop, ∀ u ∈ s, mass H X (doubleLoss P u.1 u.2 X) ≤ ε :=
    (s.eventually_all).mpr fun u _ => fixed_cost P hi u.1 u.2 H ε he
  filter_upwards [ht] with X hx
  refine le_trans ?_ ((sum_le_card_nsmul _ _ _ hx).trans_eq ?_)
  · simp only [mass,sum_filter]
    rw [sum_comm (s := s)]
    refine sum_le_sum fun p hp => ?_
    have hw := wpos hp
    have hw' (u : Finset ℤ × Finset ℤ) (_ : u ∈ s) :
        0 ≤ if doubleLoss P u.1 u.2 X p then w p else 0 := by split <;> simp [hw]
    split
    · rename_i ho
      obtain ⟨pr,hd,V,hV,l,hl,m,hm,hne,A,hA,B,hB,hr,hv⟩ := ho
      have hu : (A,B) ∈ s := mem_product.mpr ⟨mem_powerset.mpr hA,mem_powerset.mpr hB⟩
      have hb : doubleLoss P A B X p := ⟨pr,hd,V,hV,l,hl,m,hm,hne,hr,hv⟩
      simpa only [ite_eq_left hb] using single_le_sum hw' hu
    · exact sum_nonneg hw'
  · rw [nsmul_eq_mul]
    unfold ε; field_simp
end SecondUnion.Geometry
end
