import Conjectures.Goldbach.ZwsSharp.CubatureSound
import Conjectures.Goldbach.ZwsSharp.CubatureUpperWitness
import Conjectures.Goldbach.ZwsSharp.CubatureWitness

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: EndpointTriple, EndpointColumn, EndpointRow, EndpointCertified. Grouped and scoped for this proof. -/
/- EndpointTriple.lean -/
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Endpoint.Dual
open Cubature Cubature.Grid Cubature.Rule

def cell (k : Tile 20) :=
  Sum.elim (fun j => up k.1.val j.val) (fun j => down k.1.val j.val) k.2

def witness (g h : ℕ → ℕ → Q) (k : Tile 20) :=
  Sum.elim (fun j => g k.1.val j.val) (fun j => h k.1.val j.val) k.2

def tileScore (g h : ℕ → ℕ → Q) (k : Tile 20) := score (cell k) (witness g h k)

theorem valid_cell (k : Tile 20) : (cell k).valid := by
  rcases k with ⟨i,j|j⟩
  · exact up_valid (i := i.val) i.isLt (j := j.val) (by omega)
  · exact down_valid (i := i.val) i.isLt (j := j.val) (by omega)

theorem cell_parts (k : Tile 20) {r : Shape.Stream} (hr : Barycentric (coord 2 r)) :
    listing 3 (transform k r) = parts (cell k) (coord 2 r) := by
  have he : r 0 + r 1 + r 2 = 1 := bary_sum hr
  rcases k with ⟨i,j|j⟩
  · simp [listing,transform,Grid.lengths,scaled,placement,plus,pad,Shape.push,parts,
      X,Y,Z,coord,cell,up]
    linarith only [he]
  · simp [listing,transform,Grid.lengths,scaled,placement,minus,pad,Shape.push,parts,
      X,Y,Z,coord,cell,down]
    constructor
    · ring
    constructor
    · ring
    · linarith only [he]

theorem row_eq (n : ℕ) (f : ℕ → ℤ) : row n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [row,List.range_succ,List.map_append,List.sum_append,Fin.sum_univ_castSucc]
    simpa [row] using congrArg (· + f n) ih

theorem total_eq (g h : ℕ → ℕ → Q) : total g h = ∑ k : Tile 20, tileScore g h k := by
  rw [total,row_eq,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sum_type]
  conv_lhs => rw [show 20-i.val = 20-i.val-1+1 by omega, show 19-i.val = 20-i.val-1 by omega,row_eq,row_eq]
  rfl

def budget (g h : ℕ → ℕ → Q) (k : Tile 20) :=
  max ((tileScore g h k : ℝ) / base / denom) 0

theorem local_lower (g h : ℕ → ℕ → Q) (k : Tile 20) :
    ENNReal.ofReal (budget g h k) ≤
      ∫⁻ r, columnDensity (listing 3 (transform k r)) ∂uniform 2 := by
  rw [budget,ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left (show (0:ℝ≥0∞) ≤ _ from bot_le)]
  refine (score_le (valid_cell k) (witness g h k)).trans_eq (lintegral_congr_ae ?_)
  filter_upwards [coord_barycentric 2] with r hr
  rw [cell_parts k hr]

theorem grid_lower (g h : ℕ → ℕ → Q) :
    area 20 * ((total g h : ℝ) / base / denom) / 6 ≤ massV 2 := by
  have hb := column_mesh (cover (by decide : 0 < 20)) measurable_transform
    (fun _ => area_nonneg _) (fun _ => le_max_right _ _) (local_lower g h)
  rw [show (Nat.factorial (2+1):ℝ) = 6 by norm_num [Nat.factorial]] at hb
  refine le_trans ?_ hb
  rw [total_eq,Int.cast_sum,Finset.sum_div,Finset.sum_div,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (le_max_left _ _) (area_nonneg _)

end SpectralChen.Endpoint.Dual

namespace SpectralChen.Endpoint
open Cubature Cubature.Grid Cubature.Rule SpectralChen.Endpoint.Dual

theorem massV_three : 0.252419224 ≤ massV 2 := by
  refine le_trans ?_ (grid_lower positive negative)
  rw [check_total]
  norm_num [denom,area,Endpoint.Dual.scale,base,Wave.c]

end SpectralChen.Endpoint
end
end


/- EndpointColumn.lean -/
section
noncomputable section
open MeasureTheory
namespace SpectralChen.Endpoint
open Shape Wave

theorem table_of_rows (h₁ : third ≤ 0.08448049) (h₂ : high ≤ 0.04311362) : Table :=
  table_of_three h₁ h₂ (le_trans (by norm_num) massV_three)

theorem column_endpoint : (∫ w in cols, wave V₀ w ^ 2 ∂law) < 0.069252618 := by
  rw [split_column]
  norm_num [c]
  linarith only [massV_two,massV_three]

theorem column_sharp : columnIntegral < 0.06925269 := by
  rw [columnIntegral,long_shape_integral]
  have he : longCost = cols.indicator (fun w => wave V w ^ 2) := by
    ext w
    by_cases hw : 3 ≤ w.1 <;> simp [longCost,cols,Set.indicator,hw]
  rw [he, integral_indicator cols_measurable]
  have hd : Integrable (fun w => (wave V w - wave V₀ w)^2) law :=
    (memLp_two_iff_integrable_sq (mem_V.sub mem_V₀).aestronglyMeasurable).mp (mem_V.sub mem_V₀)
  have hd' := (setIntegral_le_integral (s := cols) hd
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans column_difference
  have hz := ((memLp_two_iff_integrable_sq mem_V₀.aestronglyMeasurable).mp mem_V₀).integrableOn
    (s := cols)
  have hz' := ((memLp_two_iff_integrable_sq mem_V.aestronglyMeasurable).mp mem_V).integrableOn
    (s := cols)
  have h₁ := hz.const_mul (0.00000002 : ℝ)
  have h₂ := (hd.integrableOn (s := cols)).const_mul (50000001 : ℝ)
  have h := integral_mono hz' (hz.add (h₁.add h₂)) (fun w => square_upper (wave V₀ w) (wave V w))
  simp only [Pi.add_apply] at h
  erw [integral_add hz (h₁.add h₂),integral_add h₁ h₂,integral_const_mul,
    integral_const_mul] at h
  norm_num [alpha,j,beta,gap,c] at hd'
  linarith only [hd',column_endpoint,h]

theorem column_bound : columnIntegral < 0.06926 :=
  column_sharp.trans (by norm_num)

theorem ordinary_of_rows (ha : CompactMoments shapeSections Shape.K)
    (h : third + high ≤ 0.12761) : EventuallyChen := by
  refine ordinary_of_compact ha ?_ column_bound.le
  rw [rowIntegral,row_shape_integral]
  apply le_of_lt
  apply row_displacement
  rw [split_row]
  linarith only [h]

end SpectralChen.Endpoint
end
end


/- EndpointRow.lean -/
section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SpectralChen.Endpoint.Upper
open Cubature Cubature.Grid

def cell (k : Tile 10) :=
  Sum.elim (fun j => up k.1.val j.val) (fun j => down k.1.val j.val) k.2

def witness (k : Tile 10) :=
  Sum.elim (fun j => positive k.1.val j.val) (fun j => negative k.1.val j.val) k.2

theorem cell_test (k : Tile 10) : test (cell k) (witness k) := by
  rcases k with ⟨i,j|j⟩
  · exact positive_checked i ⟨j.val,by omega⟩
  · exact negative_checked i ⟨j.val,by omega⟩

theorem valid_cell (k : Tile 10) : (cell k).valid := by
  rcases k with ⟨i,j|j⟩
  · change (up i.val j.val).valid
    simp only [Cell.valid,up]
    exact ⟨Or.inl ⟨trivial,by omega,by omega,by omega⟩,by ring⟩
  · change (down i.val j.val).valid
    simp only [Cell.valid,down]
    exact ⟨Or.inr ⟨trivial,by omega,by omega,by omega⟩,by ring⟩

theorem cell_parts (k : Tile 10) {r : Shape.Stream} (hr : Barycentric (coord 2 r)) :
    listing 3 (transform k r) = (cell k).parts (coord 2 r) := by
  have he : r 0 + r 1 + r 2 = 1 := Dual.bary_sum hr
  obtain ⟨hx,hy,hz⟩ := linear_coords (cell k) hr
  rw [Cell.parts,hx,hy,hz]
  rcases k with ⟨i,j|j⟩
  · simp [listing,transform,Grid.lengths,scaled,placement,plus,pad,Shape.push,coord,cell,up]
    linarith only [he]
  · simp [listing,transform,Grid.lengths,scaled,placement,minus,pad,Shape.push,coord,cell,down]
    constructor
    · ring
    constructor
    · ring
    · linarith only [he]

theorem sum_eq : total = ∑ k : Tile 10, (witness k).score := by
  rw [total,show row = Dual.row from rfl,Dual.row_eq,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sum_type]
  conv_lhs => rw [show 10-i.val = 10-i.val-1+1 by omega,show 9-i.val = 10-i.val-1 by omega,
    Dual.row_eq,Dual.row_eq]
  rfl

theorem row_upper :
    third ≤ area 10 * ((total:ℝ) / 60 / 10000000) / 6 := by
  have hu (k : Tile 10) := local_upper (valid_cell k) (cell_test k)
  rw [sum_eq,Int.cast_sum,Finset.sum_div,Finset.sum_div,Finset.mul_sum]
  apply third_mesh (cover (by decide : 0 < 10)) measurable_transform
    (fun _ => area_nonneg _) (fun k => (hu k).1)
  intro k
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hu k).2
  filter_upwards [coord_barycentric 2] with r hr
  rw [cell_parts k hr]

end SpectralChen.Endpoint.Upper

namespace SpectralChen.Endpoint

theorem third_sharp : third < 0.084426385 := by
  refine lt_of_le_of_lt Upper.row_upper ?_
  rw [Upper.total_eq]
  norm_num [Cubature.Grid.area]

theorem table_of_high (h : high ≤ 0.04311362) : Table :=
  table_of_rows (third_sharp.le.trans (by norm_num)) h

theorem row_of_high (h : high ≤ 0.043183615) : rowIntegral < 0.12762 := by
  rw [rowIntegral,Shape.row_shape_integral]
  apply row_displacement
  rw [split_row]
  linarith only [h,third_sharp]

theorem ordinary_of_high (ha : CompactMoments shapeSections Shape.K)
    (h : high ≤ 0.043183615) : EventuallyChen :=
  ordinary_of_compact ha (row_of_high h).le column_bound.le

end SpectralChen.Endpoint
end
end


/- EndpointCertified.lean -/
section
namespace SpectralChen.Endpoint
open Mesh

theorem high_certified (h : Chunk [] 75497472000 117334084754560073859072) :
    high < 0.04317072 := by
  apply lt_of_le_of_lt (certified h (by norm_num [massScale,D]))
  norm_num [costScale,massScale,D,Mesh.scale]

end SpectralChen.Endpoint
end
