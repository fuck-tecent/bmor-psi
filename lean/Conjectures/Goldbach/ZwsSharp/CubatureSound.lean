import Conjectures.Goldbach.ZwsSharp.CubatureTangent

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: CubatureLeaf, CubaturePacking, CubatureSound. Grouped and scoped for this proof. -/
/- CubatureLeaf.lean -/
section
noncomputable section
namespace SpectralChen.Endpoint.Mesh
open Cubature Shape Wave

variable {v : T}

def T.mid (v : T) := point v.real (centroid v.wt)

theorem mid_pos (h : Active v.real v.wt) : 0 < len v.mid := by
  have hp (i) : 0 < weights v.wt i := add_pos (h.w_pos i) (Finset.sum_pos (fun j _ => h.w_pos j) Finset.univ_nonempty)
  exact h.positive (centroid_barycentric h.w_pos)
    (fun i => div_pos (hp i) (Finset.sum_pos (fun j _ => hp j) Finset.univ_nonempty))

theorem even_eq (hv : Domain v) (h : Active v.real v.wt)
    {t u : ℕ} {x y : ℝ} (ht : t / (D:ℝ) = x) (hu : u / (D:ℝ) = y)
    (hg : linearOn v.real (G x y)) (hr : linearOn v.real (R x y)) :
    evenTable (len v.mid) v.mid.1 v.mid.2.1 v.mid.2.2 x y =
      5 * (v.even t u:ℝ) / ((v.length v.cent:ℝ)*D*v.factor) := by
  have b := centered h
  change (G x y v.mid - R x y v.mid)/(2*a) = _
  rw [T.even,Int.cast_mul,Int.cast_sub,b.cross hv ht hu hg,b.reflected hv ht hu hr,b.length hv]
  have hs := mid_pos h
  have he := b.pos
  have hd := Dpos
  unfold T.mid at hs ⊢
  unfold a
  field_simp
  ring

theorem odd_eq (hv : Domain v) (h : Active v.real v.wt)
    {t u : ℕ} {x y : ℝ} (ht : t / (D:ℝ) = x) (hu : u / (D:ℝ) = y)
    (hg : linearOn v.real (G x y)) (hr : linearOn v.real (R x y))
    (hm : linearOn v.real (m x)) (hn : linearOn v.real (m y)) :
    oddTable (len v.mid) v.mid.1 v.mid.2.1 v.mid.2.2 x y =
      5 * (v.odd t u:ℝ) / ((v.length v.cent:ℝ)*D*v.factor) := by
  have b := centered h
  change (G x y v.mid + R x y v.mid)/(2*a) - m x v.mid * m y v.mid / (a * len v.mid) = _
  simp only [T.odd,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_ofNat,b.cross hv ht hu hg,
    b.reflected hv ht hu hr,b.length hv,b.mass hv ht hm,b.mass hv hu hn]
  have hs := mid_pos h
  have he := b.pos
  have hd := Dpos
  unfold T.mid at hs ⊢
  unfold a
  field_simp
  ring

theorem leaf_upper (hv : Domain v) (h : Active v.real v.wt)
    {k j : ℕ} (hk : 0 < k) (hj : 0 < j) :
    bound v.real v.wt (param k) (param j) ≤ (v.cap k j:ℝ) / scale := by
  have b := centered h
  have hs : 0 < (v.length v.cent:ℝ) := by
    rw [b.length hv]
    exact mul_pos (mul_pos Dpos b.pos) (mid_pos h)
  have E := support_bound hk b.pos hs v.even
    (evenTable (len v.mid) v.mid.1 v.mid.2.1 v.mid.2.2)
    (even_eq hv h lo_eq lo_eq h.Gaa h.Raa) (even_eq hv h lo_eq hi_eq h.Gab h.Rab)
    (even_eq hv h hi_eq hi_eq h.Gbb h.Rbb)
  have O := support_bound hj b.pos hs v.odd
    (oddTable (len v.mid) v.mid.1 v.mid.2.1 v.mid.2.2)
    (odd_eq hv h lo_eq lo_eq h.Gaa h.Raa h.ma h.ma)
    (odd_eq hv h lo_eq hi_eq h.Gab h.Rab h.ma h.mb)
    (odd_eq hv h hi_eq hi_eq h.Gbb h.Rbb h.mb h.mb)
  rw [le_div_iff₀ Spos,T.cap,Int.cast_add]
  refine le_trans (le_of_eq ?_) (add_le_add E O)
  unfold bound cap T.mid T.factor
  ring

theorem cell_bound {k j : ℕ} {path : List Plane} (h : v.ok path k j = true) :
    CellBound v.real ((v.score k j:ℝ)/scale) := by
  simp only [T.ok,Bool.and_eq_true] at h
  have hv := domain h.1.1.1.2
  have ha := affinity h.1.1.2 hv
  by_cases hk : k = 0
  · simp only [hk,ite_true,decide_eq_true_eq] at h
    exact .skip ha hv.lengths hv.interior (skipped hv ha h.2.2 h.2.1)
      (by simp [T.score,hk])
  simp only [hk,ite_false,Bool.and_eq_true,decide_eq_true_eq] at h
  have h₁ := regular hv ha h.2.2
  have h₂ := Nat.pos_of_ne_zero hk
  simp only [T.score,hk,ite_false]
  exact .active v.wt (param k) (param j) h₁ (.inl (param_pos h₂)) (.inl (param_pos h.2.1))
    (leaf_upper hv h₁ h₂ h.2.1)

end SpectralChen.Endpoint.Mesh
end
end


/- CubaturePacking.lean -/
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Endpoint.Mesh
open Cubature

theorem T.det_eq (v : T) :
    |(sides v.real).det| = (v.det:ℝ) / (D:ℝ)^3 := by
  rw [Matrix.det_fin_three,
    show sides v.real 0 0 = (v.a.real).1 - (v.d.real).1 from rfl,
    show sides v.real 0 1 = (v.b.real).1 - (v.d.real).1 from rfl,
    show sides v.real 0 2 = (v.c.real).1 - (v.d.real).1 from rfl,
    show sides v.real 1 0 = (v.a.real).2.1 - (v.d.real).2.1 from rfl,
    show sides v.real 1 1 = (v.b.real).2.1 - (v.d.real).2.1 from rfl,
    show sides v.real 1 2 = (v.c.real).2.1 - (v.d.real).2.1 from rfl,
    show sides v.real 2 0 = (v.a.real).2.2 - (v.d.real).2.2 from rfl,
    show sides v.real 2 1 = (v.b.real).2.2 - (v.d.real).2.2 from rfl,
    show sides v.real 2 2 = (v.c.real).2.2 - (v.d.real).2.2 from rfl]
  simp only [T.det,diff,P.real,Nat.cast_natAbs,Int.cast_abs,Int.cast_add,Int.cast_mul,Int.cast_sub,
    Int.cast_natCast]
  rw [← abs_of_pos (show 0 < (D:ℝ)^3 from pow_pos Dpos 3),← abs_div]
  congr 1
  ring

def regionIn : List Plane → Set Triple
  | [] => chamber ∩ region
  | f::l => {p | 0 < f.real p} ∩ regionIn l

theorem measurable_in (l : List Plane) : MeasurableSet (regionIn l) := by
  induction l with
  | nil => exact measurable_chamber.inter measurable_region
  | cons f l ih =>
    have h : Measurable f.real := by unfold Plane.real; fun_prop
    exact (measurableSet_lt measurable_const h).inter ih

variable {v : T}

theorem T.mem_base (h : boundaries.all v.fits = true)
    {l : Vert → ℝ} (hl : Barycentric l) (hp : ∀ i, 0 < l i) :
    point v.real l ∈ regionIn [] := by
  simp only [boundaries,List.all_cons,Bool.and_eq_true] at h
  have hx := T.interior h.1 hl hp
  have hy := T.interior h.2.1 hl hp
  have hz := T.interior h.2.2.1 hl hp
  have hs := T.interior h.2.2.2.1 hl hp
  norm_num [Plane.real,D] at hx hy hz hs
  simp only [regionIn,mem_inter_iff,chamber,region,mem_ofPred,mem_Ioc]
  constructor
  · constructor <;> linarith
  refine ⟨⟨hx,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem T.mem_in (h : boundaries.all v.fits = true)
    {path : List Plane} (hf : path.all v.fits = true)
    {l : Vert → ℝ} (hl : Barycentric l) (hp : ∀ i, 0 < l i) :
    point v.real l ∈ regionIn path := by
  induction path with
  | nil => exact T.mem_base h hl hp
  | cons f path ih =>
    rw [List.all_cons,Bool.and_eq_true] at hf
    exact ⟨T.interior hf.1 hl hp,ih hf.2⟩

def massScale : ℝ := 6 * (D:ℝ)^3

theorem mass_pos : 0 < massScale := mul_pos (by norm_num) (pow_pos Dpos _)

theorem cell_eq (v : T) : cellLaw v.real =
    ENNReal.ofReal (v.det / massScale) • (uniform 3).map (sampleCell v.real) := by
  rw [cellLaw,T.det_eq,massScale,div_div,mul_comm ((D:ℝ)^3)]

theorem cell_pack (h : boundaries.all v.fits = true)
    {path : List Plane} (hf : path.all v.fits = true) (hd : 0 < v.det) :
    cellLaw v.real ≤ volume.restrict (regionIn path) := by
  have he : (sides v.real).det ≠ 0 := by
    rw [← abs_ne_zero,T.det_eq]
    exact (div_pos (by exact_mod_cast hd) (pow_pos Dpos _)).ne'
  have ha : ∀ᵐ p ∂cellLaw v.real, p ∈ regionIn path := by
    rw [cell_eq]
    apply Measure.ae_smul_measure
    apply (ae_map_iff (p := fun x => x ∈ regionIn path)
      (sampleCell_measurable v.real).aemeasurable (measurable_in path)).mpr
    filter_upwards [coord_barycentric 3,uniform_inside 3] with r hr hi
    exact T.mem_in h hf hr hi.1
  exact (Measure.restrict_eq_self_of_ae_mem ha).symm.le.trans
    (Measure.restrict_mono (Subset.refl _) (law_bound he))

end SpectralChen.Endpoint.Mesh
end
end


/- CubatureSound.lean -/
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Endpoint.Mesh
open Cubature

def costScale : ℝ := massScale * scale

theorem cost_pos : 0 < costScale := mul_pos mass_pos Spos

def Packed (path : List Plane) (n : ℕ) (q : ℤ) : Prop :=
  0 ≤ q ∧ ∃ μ : Measure Triple, μ ≤ volume.restrict (regionIn path) ∧
    μ univ = ENNReal.ofReal (n / massScale) ∧
    (∫⁻ p, orderedCharge p ∂μ) ≤ ENNReal.ofReal (q / costScale)

theorem packed_leaf {path : List Plane} {v : T} {k j : ℕ}
    (h : v.ok path k j = true) : Packed path v.det (v.det * v.score k j) := by
  obtain ⟨hn,hu⟩ := (cell_bound h).upper
  have hq : 0 ≤ v.score k j := by
    have := (le_div_iff₀ Spos).mp hn
    rw [zero_mul] at this
    exact_mod_cast this
  simp only [T.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨mul_nonneg (Int.natCast_nonneg _) hq, cellLaw v.real,
    cell_pack h.1.1.1.2 h.1.1.1.1 h.1.2,?_,?_⟩
  · rw [cell_eq,smul_apply,smul_eq_mul,
      Measure.map_apply (sampleCell_measurable _) MeasurableSet.univ,preimage_univ,
      measure_univ,mul_one]
  rw [cell_eq,lintegral_smul_measure,smul_eq_mul,Int.cast_mul,Int.cast_natCast,
    costScale,← div_mul_div_comm,ENNReal.ofReal_mul (div_nonneg (by positivity) mass_pos.le)]
  exact mul_le_mul_of_nonneg_left hu bot_le

theorem packed_branch {path : List Plane} {f : Plane} {n m : ℕ} {p q : ℤ}
    (left : Packed (f::path) n p) (right : Packed (f.neg::path) m q) :
    Packed path (n+m) (p+q) := by
  obtain ⟨hp,μ,hμ,mμ,cμ⟩ := left
  obtain ⟨hq,ν,hν,mν,cν⟩ := right
  have hd : Disjoint (regionIn (f::path)) (regionIn (f.neg::path)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hn : 0 < f.neg.real x := hy.1
    rw [Plane.neg_eq] at hn
    exact hx.1.not_ge (neg_pos.mp hn).le
  refine ⟨add_nonneg hp hq,μ+ν,?_,?_,?_⟩
  · refine (add_le_add hμ hν).trans ?_
    rw [← Measure.restrict_union hd (measurable_in (f.neg::path))]
    exact Measure.restrict_mono (union_subset inter_subset_right inter_subset_right) le_rfl
  · rw [add_apply,mμ,mν,Nat.cast_add,add_div,
      ENNReal.ofReal_add (div_nonneg (by positivity) mass_pos.le)
        (div_nonneg (by positivity) mass_pos.le)]
  rw [lintegral_add_measure,Int.cast_add,add_div,
    ENNReal.ofReal_add (div_nonneg (by exact_mod_cast hp) cost_pos.le)
      (div_nonneg (by exact_mod_cast hq) cost_pos.le)]
  exact add_le_add cμ cν

theorem packed {path : List Plane} {t : Tree} (h : t.valid path = true) :
    Packed path t.size t.charge := by
  induction t generalizing path with
  | leaf v k j => exact packed_leaf h
  | branch f a b iha ihb =>
    rw [Tree.valid,Bool.and_eq_true] at h
    exact packed_branch (iha h.1) (ihb h.2)

theorem certified {n : ℕ} {q : ℤ} (h : Chunk [] n q)
    (hs : n / massScale = (1:ℝ)/36) :
    high ≤ q / costScale := by
  obtain ⟨t,ht,rfl,rfl⟩ := h
  obtain ⟨hq,μ,hμ,hm,hc⟩ := packed ht
  have he : volume.restrict (regionIn []) = simplex3.restrict chamber := by
    rw [volume_eq,Measure.restrict_restrict measurable_chamber,regionIn]
  rw [he] at hμ
  have hu : μ univ = (simplex3.restrict chamber) univ := by
    rw [hm,hs,chamber_mass,ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 36)]
    norm_num
  let : IsFiniteMeasure μ := ⟨by rw [hm]; exact ENNReal.ofReal_lt_top⟩
  rw [Measure.eq_of_le_of_measure_univ_eq hμ hu,← high_sorted] at hc
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (by exact_mod_cast hq) cost_pos.le)).mp hc

end SpectralChen.Endpoint.Mesh
end
end
