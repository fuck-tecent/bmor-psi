import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.FibreModel

namespace BilateralAnchor

noncomputable section

abbrev Tone := AddCircle (1 : ℝ)

/-- The rational solenoid as additive characters in the product of circles. -/
def soloSub : AddSubgroup (ℚ → Tone) :=
  { add_mem' := by
      intro x y hx hy a b
      simp only [Pi.add_apply, hx a b, hy a b]
      abel
    carrier := {x | ∀ a b, x (a+b) = x a + x b}
    zero_mem' := by intro a b; simp
    neg_mem' := by
      intro x hx a b
      simp only [Pi.neg_apply, hx a b]
      abel }

abbrev Solo := ↥soloSub

def soloHom (x : Solo) : ℚ →+ Tone where
  toFun := x.val
  map_zero' := by simpa using (x.property 0 0).symm
  map_add' := x.property

def soloReal (r : ℝ) : Solo :=
  ⟨fun q => (((q : ℝ) * r : ℝ) : Tone), by
    intro a b
    simp only [Rat.cast_add, add_mul, AddCircle.coe_add]⟩

@[simp] theorem soloHom_apply (x : Solo) (q : ℚ) : soloHom x q = x.val q := rfl

@[simp] theorem soloReal_apply (r : ℝ) (q : ℚ) :
    (soloReal r).val q = (((q : ℝ) * r : ℝ) : Tone) := rfl

end

end BilateralAnchor

open Finset Filter
open scoped Topology

namespace BilateralAnchor

theorem soloSub_closed : IsClosed (soloSub : Set (ℚ → Tone)) := by
  change IsClosed {x : ℚ → Tone | ∀ a b, x (a+b) = x a + x b}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_eq (continuous_apply (a+b)) ((continuous_apply a).add (continuous_apply b))

instance soloCompactSpace : CompactSpace Solo :=
  isCompact_iff_compactSpace.mp soloSub_closed.isCompact

instance soloSecondCountableTopology : SecondCountableTopology Solo := by
  have : SecondCountableTopology Tone :=
    inferInstanceAs (SecondCountableTopology (ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)))
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

theorem finite_den (s : Finset ℚ) : ∃ d : ℕ, 0 < d ∧
    ∀ q ∈ s, ∃ n : ℤ, q = n • (1 / (d : ℚ)) := by
  let d := ∏ q ∈ s, q.den
  have hd : 0 < d := prod_pos fun q _ => q.den_pos
  refine ⟨d, hd, ?_⟩
  intro q hq
  have h : q.den ∣ d := dvd_prod_of_mem Rat.den hq
  obtain ⟨m, hm⟩ := h
  have hm0 : m ≠ 0 := by
    intro hz
    rw [hm, hz, mul_zero] at hd
    exact (lt_irrefl _ hd)
  refine ⟨q.num * (m : ℤ), ?_⟩
  rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, hm, Nat.cast_mul, ← mul_div_assoc,
    mul_one, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hm0), Rat.num_div_den]

theorem soloReal_continuous : Continuous soloReal := by
  apply Continuous.subtype_mk
  exact continuous_pi fun q =>
    (AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_const.mul continuous_id : Continuous (fun r : ℝ => (q : ℝ)*r))

/-- Each character agrees with a real character on any prescribed finite
set of rational coordinates. -/
theorem soloReal_match (x : Solo) (s : Finset ℚ) :
    ∃ r : ℝ, ∀ q ∈ s, (soloReal r).val q = x.val q := by
  obtain ⟨d, hd, hn⟩ := finite_den s
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (t : Tone) = x.val (1 / (d : ℚ)) :=
    QuotientAddGroup.mk_surjective _
  have he : (soloReal (d*t)).val (1 / (d : ℚ)) = x.val (1 / (d : ℚ)) := by
    rw [soloReal_apply, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
      show 1 / (d : ℝ) * (d*t) = t by field_simp]
    exact ht
  refine ⟨d*t, ?_⟩
  intro q hq
  obtain ⟨n, heq⟩ := hn q hq
  change soloHom (soloReal (d*t)) q = soloHom x q
  rw [heq, map_zsmul, map_zsmul, soloHom_apply, soloHom_apply, he]

theorem soloReal_dense : DenseRange soloReal := by
  intro x
  choose r hr using soloReal_match x
  have h : Tendsto (fun s => soloReal (r s)) atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro q
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ({q} : Finset ℚ)] with s hs
    exact (hr s q (hs (mem_singleton_self q))).symm
  exact mem_closure_of_tendsto h (Eventually.of_forall fun _ => Set.mem_range_self _)

instance soloConnectedSpace : ConnectedSpace Solo := by
  let _ := soloReal_dense.preconnectedSpace soloReal_continuous
  exact ⟨⟨0⟩⟩

end BilateralAnchor

namespace BilateralAnchor

theorem dyadic_dense :
    Dense {t : AddCircle (1 : ℝ) | ∃ k : ℕ, ∃ a : ℤ, t = ↑((a : ℝ) / (2 : ℝ)^k)} := by
  let D := {x : ℝ | ∃ k : ℕ, ∃ a : ℤ, x = (a : ℝ) / 2^k}
  have hD : Dense D := by
    refine dense_iff_exists_between.mpr fun x y hxy => ?_
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (y - x)) (by norm_num : (1 : ℝ) < 2)
    have hp : 0 < (2 : ℝ)^k := by positivity
    have he := (div_lt_iff₀ (sub_pos.mpr hxy)).mp hk
    let a := ⌊x * 2^k⌋ + 1
    refine ⟨(a : ℝ) / 2^k, ⟨k, a, rfl⟩, (lt_div_iff₀ hp).mpr ?_, (div_lt_iff₀ hp).mpr ?_⟩
    · simp [a]
    · simp only [a, Int.cast_add, Int.cast_one]
      linarith [Int.floor_le (x * 2^k)]
  let π := fun x : ℝ => (x : AddCircle (1 : ℝ))
  have hs : Function.Surjective π := fun t => QuotientAddGroup.mk_surjective t
  have hc : Continuous π := AddCircle.continuous_mk' (1 : ℝ)
  refine (hs.denseRange.dense_image hc hD).mono ?_
  rintro _ ⟨x, ⟨k, a, rfl⟩, rfl⟩
  exact ⟨k, a, rfl⟩

theorem dyadic_choose (k : ℕ) (a : ℤ) (d : ℕ) (hd : 0 < d)
    (s : Finset ℕ) (hs : ∀ m ∈ s, Odd m) :
    ∃ r : ℝ, (↑(r * ((1 : ℝ) / d)) : AddCircle (1 : ℝ)) = ↑((a : ℝ) / (2 : ℝ)^k) ∧
      ∀ m ∈ s, (↑(r * ((2 : ℝ)^k / m)) : AddCircle (1 : ℝ)) = 0 := by
  let L := ∏ m ∈ s, m
  have hc : Nat.Coprime L 2 := Nat.coprime_prod_left_iff.mpr fun m hm =>
    (hs m hm).coprime_two_right
  let u := Nat.gcdA L (2^k)
  let v := Nat.gcdB L (2^k)
  have hbez : (1 : ℝ) = (L : ℝ) * u + (2 : ℝ)^k * v := by
    have h := Nat.gcd_eq_gcd_ab L (2^k)
    rw [(hc.pow_right k).gcd_eq_one] at h
    have hh := congrArg (fun n : ℤ => (n : ℝ)) h
    push_cast at hh
    exact hh
  let n := a * u
  let r := (d : ℝ) * (L : ℝ) * (n : ℝ) / 2^k
  refine ⟨r, ?_, ?_⟩
  · rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨-(a * v), ?_⟩
    rw [show r * (1 / (d : ℝ)) = (L : ℝ) * n / 2^k by unfold r; field_simp]
    unfold n
    rw [zsmul_eq_mul]
    push_cast
    field_simp
    linear_combination (a : ℝ) * hbez
  · intro m hm
    have hm0 : 0 < m := by
      obtain ⟨t, ht⟩ := hs m hm
      omega
    obtain ⟨b, hb⟩ : m ∣ L := Finset.dvd_prod_of_mem (fun m => m) hm
    rw [AddCircle.coe_eq_zero_iff]
    refine ⟨d * (b : ℤ) * n, ?_⟩
    unfold r
    rw [hb, zsmul_eq_mul]
    push_cast
    field_simp

end BilateralAnchor

namespace BilateralAnchor

noncomputable section

/-- The characters vanishing on all odd-denominator multiples of the dyadic scale. -/
def soloH (i : ℤ) : AddSubgroup Solo :=
  { add_mem' := by
      intro x y hx hy m hm
      change x.val _ + y.val _ = 0
      rw [hx m hm, hy m hm, add_zero]
    carrier := {x | ∀ m : ℕ, Odd m → x.val ((2 : ℚ)^i / m) = 0}
    zero_mem' := fun _ _ => rfl
    neg_mem' := by
      intro x hx m hm
      change -(x.val _) = 0
      rw [hx m hm, neg_zero] }

theorem mem_soloH (i : ℤ) (x : Solo) :
    x ∈ soloH i ↔ ∀ m : ℕ, Odd m → x.val ((2 : ℚ)^i / m) = 0 := Iff.rfl

private def soloPull (r : ℚ) (x : Solo) : Solo :=
  ⟨fun q => x.val (r*q), by
    intro a b
    simp only [mul_add]
    exact x.property _ _⟩

private theorem soloPull_continuous (r : ℚ) : Continuous (soloPull r) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun q => (continuous_apply (r*q)).comp continuous_subtype_val

private theorem soloPull_smul (n : ℕ) (x : Solo) : soloPull n x = n • x := by
  apply Subtype.ext
  funext q
  change soloHom x ((n : ℚ)*q) = n • (soloHom x q)
  rw [← nsmul_eq_mul, map_nsmul]

private theorem soloPull_cancel (a b : ℚ) (h : b*a = 1) (x : Solo) :
    soloPull a (soloPull b x) = x := by
  apply Subtype.ext
  funext q
  change x.val (b*(a*q)) = x.val q
  rw [← mul_assoc, h, one_mul]

/-- The automorphism dual to multiplication by minus two on the rationals. -/
def soloD : Solo ≃ₜ+ Solo where
  toFun := soloPull (-2)
  invFun := soloPull (-1/2)
  left_inv := soloPull_cancel _ _ (by norm_num)
  right_inv := soloPull_cancel _ _ (by norm_num)
  map_add' _ _ := rfl
  continuous_toFun := soloPull_continuous _
  continuous_invFun := soloPull_continuous _

theorem soloD_eq (x : Solo) : soloD x = -((2:ℕ) • x) := by
  rw [← soloPull_smul]
  apply Subtype.ext
  funext q
  change soloHom x ((-2 : ℚ) * q) = -soloHom x (((2 : ℕ) : ℚ)*q)
  rw [neg_mul, map_neg, Nat.cast_ofNat]

theorem soloH_scale (i : ℤ) (x : Solo) : x ∈ soloH (i+1) ↔ soloD x ∈ soloH i := by
  rw [mem_soloH, mem_soloH]
  refine forall_congr' fun m => forall_congr' fun _ => ?_
  change soloHom x ((2 : ℚ)^(i+1) / m) = 0 ↔
    soloHom x ((-2 : ℚ) * ((2 : ℚ)^i / m)) = 0
  have he : (-2 : ℚ) * ((2 : ℚ)^i / m) = -((2 : ℚ)^(i+1) / m) := by
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
    ring
  rw [he, map_neg, neg_eq_zero]

theorem soloH_mono : Monotone soloH := by
  apply monotone_int_of_le_succ
  intro i x hx
  rw [soloH_scale, soloD_eq]
  exact (soloH i).neg_mem ((soloH i).nsmul_mem hx 2)

theorem soloH_closed (i : ℤ) : IsClosed (soloH i : Set Solo) := by
  have he : (soloH i : Set Solo) =
      ⋂ m : ℕ, ⋂ _ : Odd m, {x : Solo | x.val ((2 : ℚ)^i / m) = 0} := by
    ext x
    simp only [SetLike.mem_coe, mem_soloH, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [he]
  exact isClosed_iInter fun m => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply ((2 : ℚ)^i / m)).comp continuous_subtype_val) continuous_const

theorem soloH_zero : (⋂ i, (soloH i : Set Solo)) = {0} := by
  ext x
  rw [Set.mem_iInter, Set.mem_singleton_iff]
  refine ⟨fun hx => ?_, fun h i => h.symm ▸ (soloH i).zero_mem⟩
  apply Subtype.ext
  funext q
  obtain ⟨k, m, hm, hden⟩ := Nat.exists_eq_two_pow_mul_odd q.den_ne_zero
  have hq : q.num • ((2 : ℚ)^(-(k : ℤ)) / m) = q := by
    rw [zsmul_eq_mul, zpow_neg, zpow_natCast]
    refine Eq.trans ?_ q.num_div_den
    rw [hden, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv,
      div_eq_mul_inv, mul_inv]
  have hz := (mem_soloH _ x).mp (hx (-(k : ℤ))) m hm
  change soloHom x q = 0
  rw [← hq, map_zsmul, soloHom_apply, hz, smul_zero]

theorem solo_twelve (y : Solo) : ∃ x : Solo, (12:ℕ) • x = y := by
  refine ⟨soloPull (1/12) y, ?_⟩
  rw [← soloPull_smul]
  exact soloPull_cancel _ _ (by norm_num) y

end

end BilateralAnchor

open Filter Finset
open scoped Topology
namespace BilateralAnchor

private theorem solo_eval_cont (q : ℚ) : Continuous (fun x : Solo => x.val q) :=
  (continuous_apply q).comp continuous_subtype_val

/-- Compactness solves the infinitely many odd denominator conditions
after a dyadic value at a single coordinate has been prescribed. -/
private theorem solo_dyadic (k : ℕ) (a : ℤ) (d : ℕ) (hd : 0 < d) :
    ∃ x ∈ soloH k, x.val (1 / (d : ℚ)) = (↑((a:ℝ) / 2^k) : Tone) := by
  let E := {x : Solo | x.val (1 / (d : ℚ)) = (↑((a:ℝ) / 2^k) : Tone)}
  let F (m : ℕ) := {x : Solo | Odd m → x.val ((2:ℚ)^(k : ℤ) / m) = 0}
  have he : IsCompact E := (isClosed_eq (solo_eval_cont _) continuous_const).isCompact
  have hf (m : ℕ) : IsClosed (F m) := by
    by_cases hm : Odd m
    · simp only [F, hm, true_implies]
      exact isClosed_eq (solo_eval_cont _) continuous_const
    · simp [F, hm]
  have hfin (s : Finset ℕ) : (E ∩ ⋂ m ∈ s, F m).Nonempty := by
    classical
    obtain ⟨r,hr,hr'⟩ := dyadic_choose k a d hd (s.filter Odd) fun m h => (mem_filter.mp h).2
    refine ⟨soloReal r, ?_, Set.mem_iInter₂.mpr ?_⟩
    · change (soloReal r).val _ = _
      simpa only [soloReal_apply, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, mul_comm] using hr
    · intro n hn ho
      simpa only [soloReal_apply, zpow_natCast, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat,
        Rat.cast_natCast, mul_comm] using hr' n (mem_filter.mpr ⟨hn,ho⟩)
  obtain ⟨x,hx,hx'⟩ := he.inter_iInter_nonempty F hf hfin
  exact ⟨x,(mem_soloH _ _).2 (fun m => Set.mem_iInter.mp hx' m),hx⟩

theorem soloH_dense : Dense (⋃ i, (soloH i : Set Solo)) := by
  let E := closure (⋃ i, (soloH i : Set Solo))
  have hc : IsClosed E := isClosed_closure
  have hp (d : ℕ) (hd : 0 < d) (t : Tone) : ∃ x ∈ E, x.val (1/(d:ℚ)) = t := by
    let f := fun x : Solo => x.val (1/(d:ℚ))
    have hclosed : IsClosed (f '' E) := (hc.isCompact.image (solo_eval_cont _)).isClosed
    suffices t ∈ f '' E from this
    refine closure_minimal ?_ hclosed (dyadic_dense t)
    rintro _ ⟨k,a,rfl⟩
    obtain ⟨x,hx,he⟩ := solo_dyadic k a d hd
    exact ⟨x,subset_closure (Set.mem_iUnion.mpr ⟨k,hx⟩),he⟩
  intro x
  have hs (s : Finset ℚ) : ∃ y ∈ E, ∀ q ∈ s, y.val q = x.val q := by
    obtain ⟨d,hd,hd'⟩ := finite_den s
    obtain ⟨y,hy,hx⟩ := hp d hd (x.val (1/(d:ℚ)))
    refine ⟨y,hy,fun q hq => ?_⟩
    obtain ⟨n,hn⟩ := hd' q hq
    change soloHom y q = soloHom x q
    rw [hn, map_zsmul, map_zsmul, soloHom_apply, soloHom_apply, hx]
  choose y hy hy' using hs
  have ht : Tendsto y atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro q
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ({q} : Finset ℚ)] with s hs
    exact (hy' s q (hs (mem_singleton_self q))).symm
  exact hc.mem_of_tendsto ht (Eventually.of_forall hy)

end BilateralAnchor

open MeasureTheory Filter
open scoped Topology

namespace BilateralAnchor
noncomputable section

variable (ι : Type*)

def soloPowerH (j : ℤ) : AddSubgroup (ι → Solo) :=
  { add_mem' := fun hx hy i => (soloH j).add_mem (hx i) (hy i)
    carrier := {x | ∀ i, x i ∈ soloH j}
    zero_mem' := fun _ => (soloH j).zero_mem
    neg_mem' := fun hx i => (soloH j).neg_mem (hx i) }

def soloPowerD : (ι → Solo) ≃ₜ+ (ι → Solo) where
  toFun x i := soloD (x i)
  invFun x i := soloD.symm (x i)
  left_inv x := funext fun i => soloD.symm_apply_apply (x i)
  right_inv x := funext fun i => soloD.apply_symm_apply (x i)
  map_add' x y := funext fun i => map_add soloD (x i) (y i)
  continuous_toFun := continuous_pi fun i => soloD.continuous.comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i => soloD.symm.continuous.comp (continuous_apply i)

theorem soloPowerH_dense : Dense (⋃ j, (soloPowerH ι j : Set (ι → Solo))) := by
  classical
  refine dense_iff_inter_open.mpr ?_
  rintro U hu ⟨x,hx⟩
  obtain ⟨I,u,h,hs⟩ := isOpen_pi_iff.mp hu x hx
  have hv (i : ι) : ∃ y : Solo, ∃ j : ℤ, y ∈ soloH j ∧ (i ∈ I → y ∈ u i) := by
    by_cases hi : i ∈ I
    · obtain ⟨z,hz,hz'⟩ := soloH_dense.exists_mem_open (h i hi).1 ⟨x i,(h i hi).2⟩
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
      exact ⟨z,j,hj,fun _ => hz'⟩
    · exact ⟨0,0,(soloH 0).zero_mem,by simp [hi]⟩
  choose y j hy hy' using hv
  obtain ⟨b,hb⟩ := (I.finite_toSet.image j).bddAbove
  let w := fun i => if i ∈ I then y i else (0 : Solo)
  refine ⟨w,hs ?_,Set.mem_iUnion.mpr ⟨b,?_⟩⟩
  · intro i hi
    simpa only [w,ite_eq_left (show i ∈ I from hi)] using hy' i hi
  · intro i
    by_cases hi : i ∈ I
    · simpa only [w,ite_eq_left hi] using soloH_mono (hb (Set.mem_image_of_mem j hi)) (hy i)
    · simpa only [w,ite_eq_right hi] using (soloH b).zero_mem

theorem soloPowerH_closed (j : ℤ) : IsClosed (soloPowerH ι j : Set (ι → Solo)) := by
  change IsClosed {x : ι → Solo | ∀ i, x i ∈ soloH j}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => (soloH_closed j).preimage (continuous_apply i)

theorem soloPowerH_zero : (⋂ j, (soloPowerH ι j : Set (ι → Solo))) = {0} := by
  ext x
  rw [Set.mem_iInter, Set.mem_singleton_iff]
  refine ⟨fun hx => ?_, fun h i => h.symm ▸ (soloPowerH ι i).zero_mem⟩
  funext i
  have hz : x i ∈ ⋂ j, (soloH j : Set Solo) := Set.mem_iInter.mpr fun j => hx j i
  rw [soloH_zero] at hz
  exact hz

theorem soloPowerD_eq (x : ι → Solo) : soloPowerD ι x = -((2 : ℕ) • x) :=
  funext fun i => soloD_eq (x i)

theorem soloPower_twelve (y : ι → Solo) : ∃ x : ι → Solo, (12:ℕ) • x = y := by
  choose x hx using fun i => solo_twelve (y i)
  exact ⟨x,funext hx⟩

variable [Countable ι] [MeasurableSpace (ι → Solo)] [BorelSpace (ι → Solo)]

theorem soloPower_averages :
    ∃ m : ℤ → Measure (ι → Solo), (∀ i, IsProbabilityMeasure (m i)) ∧
      FibreAverages (soloPowerD ι) m :=
  fibreChain (soloPowerD ι) (soloPowerH ι) (fun _ _ h _ hx i => soloH_mono h (hx i))
    (soloPowerH_closed ι) (soloPowerH_zero ι) (soloPowerH_dense ι)
    (fun j x => forall_congr' fun i => soloH_scale j (x i))

/-- The same measurable rule applies at every site and for all translations. -/
def layerTest {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    (μ : Measure G) (τ : ℝ) (L : Set G → ℤ) : Prop :=
  (∀ {α : Type} [MeasurableSpace α] {A : α → Set G},
    MeasurableSet {p : α × G | p.2 ∈ A p.1} → Measurable (fun x => L (A x))) ∧
  (∀ {A B C : Set G} (a b c : G), MeasurableSet A → MeasurableSet B → MeasurableSet C →
    1/4 + 2*τ < μ.real A → 1/4 + 2*τ < μ.real B → 1/4 + 2*τ < μ.real C →
    (∀ᵐ z ∂μ.prod μ, ¬(z.1 - 6 • z.2 + a ∈ A ∧ z.1 + 6 • z.2 + c ∈ C ∧
      z.1 + b ∈ B)) → tied (L A) (L B - 1) (L C))

theorem soloPower_test (μ : Measure (ι → Solo)) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    {τ : ℝ} (ht : 0 < τ) (ht' : τ < 1/8) : ∃ L, layerTest μ τ L := by
  obtain ⟨m,hm,hm'⟩ := soloPower_averages ι
  let : ∀ i, IsProbabilityMeasure (m i) := hm
  refine ⟨fibreLevel μ m τ, ?_, ?_⟩
  · intro α _ A ha
    exact fibreLevel_measurable μ m τ ha
  · intro A B C a b c
    exact fibre_triple (soloPowerD ι) (soloPowerD_eq ι) (soloPower_twelve ι) m hm' ht ht' a b c

end
end BilateralAnchor
