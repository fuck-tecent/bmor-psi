import Conjectures.Goldbach.ZwsCentral.Part26
import Conjectures.Goldbach.ZwsCentral.Part27
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, chen-spectral/lean/SpectralChen.

-- CubatureCubic.lean
section
noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal
namespace SpectralChen.Endpoint.Upper
open Cubature Shape

theorem atom_mean (i j : ℕ) (h : i+j ≤ 3) :
    Integrable (fun r => atom 3 (coord 2 r) i j) (uniform 2) ∧
    (∫ r, atom 3 (coord 2 r) i j ∂uniform 2) =
      (i.factorial : ℝ) * j.factorial * (3-(i+j)).factorial / 60 := by
  let p : Corner → ℕ := ![i,j,3-(i+j)]
  have he : (fun r => atom 3 (coord 2 r) i j) = monomial (n := 2) p := by
    ext r
    simp [atom,coord,monomial,p,Fin.prod_univ_succ,mul_assoc]
  have hs : (∑ k, p k) = 3 := by simp [p,Fin.sum_univ_succ,← add_assoc,Nat.add_sub_of_le h]
  rw [he,uniform_monomial,hs]
  refine ⟨uniform_monomial_integrable _,?_⟩
  norm_num [p,Fin.prod_univ_succ,Nat.factorial]
  ring

theorem form_mean (q : Form) :
    Integrable (fun r => eval 3 q (coord 2 r)) (uniform 2) ∧
    (∫ r, eval 3 q (coord 2 r) ∂uniform 2) =
      ∑ i ∈ range 4, ∑ j ∈ range (4-i), (q i j : ℝ) *
        ((i.factorial : ℝ) * j.factorial * (3-(i+j)).factorial / 60) := by
  unfold eval sumTri
  norm_num only [show (3:ℕ)+1 = 4 by rfl]
  let F := fun i j r => (q i j : ℝ) * atom 3 (coord 2 r) i j
  have hi (i j : ℕ) (h : i+j ≤ 3) : Integrable (F i j) (uniform 2) :=
    (atom_mean i j h).1.const_mul _
  have hg (i : ℕ) : Integrable (fun r => ∑ j ∈ range (4-i), F i j r) (uniform 2) :=
    integrable_finsetSum _ (fun j hj => hi i j (by have := mem_range.mp hj;omega))
  refine ⟨integrable_finsetSum (range 4) (fun i _ => hg i),?_⟩
  change (∫ r, ∑ i ∈ range 4, ∑ j ∈ range (4-i), F i j r ∂uniform 2) = _
  rw [integral_finsetSum _ (fun i _ => hg i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j hj => hi i j (by have := mem_range.mp hj;omega))]
  refine sum_congr rfl fun j hj => ?_
  unfold F
  rw [integral_const_mul,(atom_mean i j (by have := mem_range.mp hj;omega)).2]

theorem cubic_mean (q : Cubic) :
    Integrable (fun r => eval 3 q.form (coord 2 r)) (uniform 2) ∧
    (∫ r, eval 3 q.form (coord 2 r) ∂uniform 2) = (q.score : ℝ) / 60 := by
  refine ⟨(form_mean _).1,(form_mean _).2.trans ?_⟩
  norm_num [Finset.sum_range_succ,Cubic.form,Cubic.score,Nat.factorial]
  ring

theorem unit_positive {c : Cell} (hc : c.valid) {l : Corner → ℝ} (hl : Barycentric l)
    (hp : ∀ i, 0 < l i) : 0 < c.X.atPoint l ∧ 0 < c.Y.atPoint l ∧ 0 < c.Z.atPoint l := by
  obtain ⟨hx,hy,hz⟩ := linear_coords c hl
  rw [hx,hy,hz]
  rcases hc.1 with ⟨hs,hx,hy,hz⟩|⟨hs,hx,hy,hz⟩
  · rw [hs]
    push_cast
    exact ⟨add_pos_of_nonneg_of_pos (by exact_mod_cast hx) (by simpa using hp 0), add_pos_of_nonneg_of_pos (by exact_mod_cast hy) (by simpa using hp 1), add_pos_of_nonneg_of_pos (by exact_mod_cast hz) (by simpa using hp 2)⟩
  · have h₁ : 1 ≤ (c.x:ℝ) := by exact_mod_cast hx
    have h₂ : 1 ≤ (c.y:ℝ) := by exact_mod_cast hy
    have h₃ : 1 ≤ (c.z:ℝ) := by exact_mod_cast hz
    rw [hs]
    push_cast
    exact ⟨by linarith [Dual.bary_sum hl,hp 1,hp 2],by linarith [Dual.bary_sum hl,hp 0,hp 2],
      by linarith [Dual.bary_sum hl,hp 0,hp 1]⟩

theorem row_eval {c : Cell} (hc : c.valid) {l : Corner → ℝ} (hl : Barycentric l) :
    endpointDensity (c.parts l) =
    charge Wave.limitRatio ((c.signal 1).atPoint l) ((c.signal 4).atPoint l) / 10 := by
  have h₁ : Wave.X (c.parts l) Wave.a = (c.signal 1).atPoint l / 10 := by
    simpa only [Int.cast_one,Wave.a] using signal_eq hc hl (t := 1) (by decide) (by decide)
  have h₂ : Wave.X (c.parts l) b₀ = (c.signal 4).atPoint l / 10 := by
    have he := signal_eq hc hl (t := 4) (by decide) (by decide)
    rw [show (↑(4:ℤ):ℝ)/10 = b₀ by norm_num [b₀]] at he
    exact he
  rw [endpointDensity, Wave.A, B₀, h₁,h₂,charge_scale,Real.sq_sqrt Wave.a_pos.le,
    charge_scale,Wave.a]
  ring

theorem row_majorant {c : Cell} {q : Cubic} (hc : c.valid) (ht : test c q)
    {l : Corner → ℝ} (hl : Barycentric l) (hp : ∀ i, 0 < l i) :
    0 ≤ eval 3 q.form l / 10000000 ∧
    rowDensity (c.parts l) ≤ ENNReal.ofReal (eval 3 q.form l / 10000000) := by
  obtain ⟨hx,hy,hz⟩ := unit_positive hc hl hp
  obtain ⟨hn,he⟩ := test_bound ht hl hx hy hz
  have hL : ∀ t ∈ c.parts l, 0 < t := by simp [Cell.parts,hx,hy,hz]
  refine ⟨by positivity,?_⟩
  rw [rowDensity,weighted,weighted_eq hL,row_eval hc hl]
  apply ENNReal.ofReal_le_ofReal
  simp only [Cell.parts,List.prod_cons,List.prod_nil,mul_one]
  field_simp
  linarith only [he]

theorem local_upper {c : Cell} {q : Cubic} (hc : c.valid) (ht : test c q) :
    0 ≤ (q.score : ℝ)/60/10000000 ∧
    (∫⁻ r, rowDensity (c.parts (coord 2 r)) ∂uniform 2) ≤
      ENNReal.ofReal ((q.score : ℝ)/60/10000000) := by
  have he : ∀ᵐ r ∂uniform 2, 0 ≤ eval 3 q.form (coord 2 r) / 10000000 ∧
      rowDensity (c.parts (coord 2 r)) ≤ ENNReal.ofReal (eval 3 q.form (coord 2 r) / 10000000) := by
    filter_upwards [coord_barycentric 2,uniform_inside 2] with r hr hr'
    exact row_majorant hc ht hr hr'.1
  have hn : 0 ≤ᵐ[uniform 2] (fun r => eval 3 q.form (coord 2 r) / 10000000) :=
    he.mono fun _ hh => hh.1
  rw [← (cubic_mean q).2,← integral_div,
    ofReal_integral_eq_lintegral_ofReal ((cubic_mean q).1.div_const _) hn]
  exact ⟨integral_nonneg_of_ae hn,lintegral_mono_ae (he.mono fun _ hh => hh.2)⟩

end SpectralChen.Endpoint.Upper
end
end

-- CubatureUpperWitness.lean
section
namespace SpectralChen.Endpoint.Upper

def positive (i j : ℕ) : Cubic :=
  (([
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,24635415,47128014,23694848,53160632,51741811,29497668⟩,
     ⟨0,0,0,0,23694848,47128014,24635415,51741811,53160632,29497668⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨147426,29012220,57630114,29508535,27781380,95426374,67932017,42883986,62993171,19768990⟩,
     ⟨29497668,87039916,87039916,29497668,97222373,192115172,97222373,106773271,106773271,39663547⟩,
     ⟨29508535,57630114,29012220,147426,67932017,95426374,27781380,62993171,42883986,19768990⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,21500347,40042369,19675864,21597063,78956529,55931784,40009418,55802081,19682635⟩,
     ⟨19665112,77979107,96847681,39663547,74618457,181772163,109270652,89001400,105986966,35256486⟩,
     ⟨39663547,96847681,77979107,19665112,109270652,181772163,74618457,105986966,89001400,35256486⟩,
     ⟨19675864,40042369,21500347,0,55931784,78956529,21597063,55802081,40009418,19682635⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨147426,27781380,42883986,19768990,29012220,95426374,62993171,57630114,67932017,29508535⟩,
     ⟨19665112,74618457,89001400,35256486,77979107,181772163,105986966,96847681,109270652,39663547⟩,
     ⟨35256486,102879961,102926193,35256486,102926193,202155235,102879961,102879961,102926193,35256486⟩,
     ⟨35256486,89001400,74618457,19665112,105986966,181772163,77979107,109270652,96847681,39663547⟩,
     ⟨19768990,42883986,27781380,147426,62993171,95426374,29012220,67932017,57630114,29508535⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,24635415,53160632,29497668,0,47128014,51741811,0,23694848,0⟩,
     ⟨29497668,97222373,106773271,39663547,87039916,192115172,106773271,87039916,97222373,29497668⟩,
     ⟨39663547,109270652,105986966,35256486,96847681,181772163,89001400,77979107,74618457,19665112⟩,
     ⟨35256486,105986966,109270652,39663547,89001400,181772163,96847681,74618457,77979107,19665112⟩,
     ⟨39663547,106773271,97222373,29497668,106773271,192115172,87039916,97222373,87039916,29497668⟩,
     ⟨29497668,53160632,24635415,0,51741811,47128014,0,23694848,0,0⟩],
    [⟨0,23694848,51741811,29497668,0,47128014,53160632,0,24635415,0⟩,
     ⟨29508535,67932017,62993171,19768990,57630114,95426374,42883986,29012220,27781380,147426⟩,
     ⟨19682635,55802081,55931784,19675864,40009418,78956529,40042369,21597063,21500347,0⟩,
     ⟨19768990,62993171,67932017,29508535,42883986,95426374,57630114,27781380,29012220,147426⟩,
     ⟨29497668,51741811,23694848,0,53160632,47128014,0,24635415,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩]
  ] : List (List Cubic)).getD i []).getD j ⟨0,0,0,0,0,0,0,0,0,0⟩

def negative (i j : ℕ) : Cubic :=
  (([
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨29497668,57892564,28641360,0,53259678,49430532,0,24581390,0,0⟩,
     ⟨29497668,87039916,87039916,29497668,51741811,103764339,51741811,23694848,23694848,0⟩,
     ⟨0,28641360,57892564,29497668,0,49430532,53259678,0,24581390,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨19667773,40303255,21459823,7505,43367034,42909803,0,27363824,0,219007⟩,
     ⟨39663547,96895304,77915383,19665112,106778136,168019533,62690494,97217919,68261851,29497668⟩,
     ⟨19665112,77915383,96895304,39663547,62690494,168019533,106778136,68261851,97217919,29497668⟩,
     ⟨7505,21459823,40303255,19667773,0,42909803,43367034,0,27363824,219007⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨19667773,43367034,27363824,219007,40303255,42909803,0,21459823,0,7505⟩,
     ⟨35256486,89025142,74574097,19673482,89038798,145080498,55925296,74569837,55813849,19674286⟩,
     ⟨35256486,102903077,102903077,35256486,105875069,209500115,105875069,109380035,109380035,39663547⟩,
     ⟨19674286,74569837,89038798,35256486,55813849,145080498,89025142,55925296,74574097,19673482⟩,
     ⟨219007,27363824,43367034,19667773,0,42909803,40303255,0,21459823,7505⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨29497668,53259678,24581390,0,57892564,49430532,0,28641360,0,0⟩,
     ⟨39663547,106778136,97217919,29497668,96895304,168019533,68261851,77915383,62690494,19665112⟩,
     ⟨35256486,105875069,109380035,39663547,102903077,209500115,109380035,102903077,105875069,35256486⟩,
     ⟨39663547,109380035,105875069,35256486,109380035,209500115,102903077,105875069,102903077,35256486⟩,
     ⟨29497668,97217919,106778136,39663547,68261851,168019533,96895304,62690494,77915383,19665112⟩,
     ⟨0,24581390,53259678,29497668,0,49430532,57892564,0,28641360,0⟩],
    [⟨29497668,51741811,23694848,0,87039916,103764339,23694848,87039916,51741811,29497668⟩,
     ⟨19665112,62690494,68261851,29497668,77915383,168019533,97217919,96895304,106778136,39663547⟩,
     ⟨19674286,55813849,55925296,19673482,74569837,145080498,74574097,89038798,89025142,35256486⟩,
     ⟨29497668,68261851,62690494,19665112,97217919,168019533,77915383,106778136,96895304,39663547⟩,
     ⟨0,23694848,51741811,29497668,23694848,103764339,87039916,51741811,87039916,29497668⟩],
    [⟨0,0,0,0,28641360,49430532,24581390,57892564,53259678,29497668⟩,
     ⟨7505,0,0,219007,21459823,42909803,27363824,40303255,43367034,19667773⟩,
     ⟨219007,0,0,7505,27363824,42909803,21459823,43367034,40303255,19667773⟩,
     ⟨0,0,0,0,24581390,49430532,28641360,53259678,57892564,29497668⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩,
     ⟨0,0,0,0,0,0,0,0,0,0⟩],
    [⟨0,0,0,0,0,0,0,0,0,0⟩]
  ] : List (List Cubic)).getD i []).getD j ⟨0,0,0,0,0,0,0,0,0,0⟩

theorem positive_checked : ∀ i : Fin 10, ∀ j : Fin (10-i.val),
    test (up i.val j.val) (positive i.val j.val) := by decide +kernel

theorem negative_checked : ∀ i : Fin 10, ∀ j : Fin (9-i.val),
    test (down i.val j.val) (negative i.val j.val) := by decide +kernel

def row (n : ℕ) (f : ℕ → ℤ) := ((List.range n).map f).sum

def total := row 10 (fun i => row (10-i) (fun j => (positive i j).score) +
    row (9-i) (fun j => (negative i j).score))

theorem total_eq : total = 60786996544 := by decide +kernel

end SpectralChen.Endpoint.Upper
end

-- EndpointPair.lean
section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal
namespace SpectralChen.Endpoint.Pair
open Shape Wave Cubature

def pair (x : ℝ) := columnDensity [x,1-x]

theorem measurable_pair : Measurable pair :=
  regular_column (.cons measurable_id (.cons (measurable_const.sub measurable_id) .nil))

theorem pair_reflect (x : ℝ) : pair (1-x) = pair x := by
  rw [pair,pair,sub_sub_cancel]
  have h : ([1-x,x] : List ℝ).Perm [x,1-x] := List.Perm.swap _ _ _
  apply symmetric_weighted (H := fun l => ENNReal.ofReal (V₀ l ^ 2)) _ h
  intro l k hp
  simp only [V₀,columnAt,numeratorAt,X,Y,diff_perm _ hp]

theorem half_eq :
    (∫⁻ x in Ioc (0:ℝ) (1/2), pair x) = ∫⁻ x in Ioc (1/2:ℝ) 1, pair x := by
  have hp := (volume : Measure ℝ).measurePreserving_sub_left 1
  have hm := Measure.restrict_map (μ := (volume : Measure ℝ)) hp.measurable
    (measurableSet_Ioc (a := (1/2:ℝ)) (b := 1))
  have he : (fun t : ℝ => 1-t) ⁻¹' Ioc (1/2) 1 = Ico 0 (1/2) := by
    ext x
    simp only [mem_preimage,mem_Ioc,mem_Ico]
    constructor <;> intro hx <;> constructor <;> linarith
  rw [hp.map_eq,he,restrict_Ico_eq_restrict_Ioc] at hm
  rw [hm,lintegral_map measurable_pair hp.measurable]
  exact lintegral_congr fun x => (pair_reflect x).symm

theorem mass_eq :
    ENNReal.ofReal (massV 1) = ∫⁻ x in Ioc (0:ℝ) (1/2), pair x := by
  rw [massV,simplexMass,ENNReal.ofReal_toReal (massV_finite 1).ne, unordered, simplex]
  change (∫⁻ x in Ioc (0:ℝ) 1, pair x) / ((1+1 : ℕ).factorial : ℝ≥0∞) = _
  have hd : Disjoint (Ioc (0:ℝ) (1/2)) (Ioc (1/2) 1) :=
    Ioc_disjoint_Ioc_of_le le_rfl
  rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1),
    lintegral_union measurableSet_Ioc hd, ← half_eq, ← two_mul]
  norm_num [Nat.factorial]
  rw [div_eq_mul_inv, mul_comm (2 : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel
    (by norm_num) (by norm_num),mul_one]

def poly (A B C D E x : ℝ) := A*x^2 + B*x + C + D*x⁻¹ + E*(1-x)⁻¹

def primitive (A B C D E u v : ℝ) :=
  A * ((v^3-u^3)/3) + B*((v^2-u^2)/2) + (v-u)*C +
    D * log (v/u) + E * log ((1-u)/(1-v))

theorem integral_poly (A B C D E : ℝ) {u v : ℝ} (hu : 0 < u ∨ D = 0)
    (huv : u ≤ v) (hv : v < 1) :
    IntegrableOn (poly A B C D E) (Ioc u v) ∧
    (∫ x in Ioc u v, poly A B C D E x) = primitive A B C D E u v := by
  have hA : IntervalIntegrable (fun x => A*x^2) volume u v :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun x => B*x) volume u v :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hC : IntervalIntegrable (fun _ => C) volume u v := intervalIntegrable_const
  have hD : IntervalIntegrable (fun x => D*x⁻¹) volume u v ∧
      (∫ x in u..v, D*x⁻¹) = D * log (v/u) := by
    rcases hu with hu|rfl
    · refine ⟨?_,by rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hu
        (hu.trans_le huv)]⟩
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le huv]
      exact continuousOn_const.mul (continuousOn_id.inv₀ fun x hx => (hu.trans_le hx.1).ne')
    · simp
  have hE : IntervalIntegrable (fun x => E*(1-x)⁻¹) volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le huv]
    exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀
      fun x hx => (sub_pos.mpr (hx.2.trans_lt hv)).ne')
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp
    ((((hA.add hB).add hC).add hD.1).add hE),?_⟩
  rw [← intervalIntegral.integral_of_le huv]
  unfold poly
  rw [intervalIntegral.integral_add (((hA.add hB).add hC).add hD.1) hE,
    intervalIntegral.integral_add ((hA.add hB).add hC) hD.1,
    intervalIntegral.integral_add (hA.add hB) hC,intervalIntegral.integral_add hA hB,
    hD.2,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x⁻¹),
    integral_inv_of_pos (sub_pos.mpr hv) (sub_pos.mpr (huv.trans_lt hv)),integral_id,integral_pow]
  norm_num [primitive]

theorem pair_expansion {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/2) :
    pair x = ENNReal.ofReal ((numeratorAt e₀ [x,1-x])^2 / (x*(1-x)) / c) := by
  have hy : 0 < 1 - x := by linarith
  rw [pair,column_eq (show ∀ t ∈ [x,1-x], 0 < t by simp [hx,hy]),
    V₀,columnAt,div_pow,Real.sq_sqrt c_pos.le,List.prod_cons,List.prod_cons,List.prod_nil,mul_one,
    div_right_comm]

theorem numerator {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/2) :
    numeratorAt e₀ [x,1-x] =
      43/100 * (7/20 - ramp (7/20-x)) +
      7/5 * ((7/20)^2 - ramp (7/20-x)^2) - 1/5 * (3/20 - ramp (3/20-x)) := by
  have he : ([x,1-x] : List ℝ).Perm [1-x,x] := List.Perm.swap _ _ _
  have ht : ∀ u ∈ [x], 0 ≤ u := by simp [hx.le]
  have h₁ : e₀ ≤ 1-x := by unfold e₀; linarith
  have h₂ : c ≤ 1-x := by unfold c; linarith
  have hX (t : ℝ) (h : t ≤ 1-x) : X [x,1-x] t = X [x] t :=
    (diff_perm _ he _).trans (X_inert ht h)
  have hY : Y [x,1-x] e₀ = Y [x] e₀ :=
    (diff_perm _ he _).trans (Y_inert ht h₁)
  rw [numeratorAt,hX _ h₁,hX _ h₂,hY]
  simp only [X,Y,diff,ramp_pos e₀_pos.le,ramp_pos c_pos.le]
  unfold alpha beta j c e₀
  ring

theorem piece (A B C D E : ℝ) {u v : ℝ} (hu : 0 < u ∨ D = 0)
    (huv : u ≤ v) (hv : v < 1)
    (he : ∀ x ∈ Ioc u v, pair x = ENNReal.ofReal (poly A B C D E x / c)) :
    ENNReal.ofReal (primitive A B C D E u v / c) ≤ ∫⁻ x in Ioc u v, pair x := by
  obtain ⟨hi,hf⟩ := integral_poly A B C D E hu huv hv
  rw [← hf, ← integral_div]
  have hg : ∀ᵐ x ∂volume.restrict (Ioc u v), pair x = ENNReal.ofReal (poly A B C D E x / c) :=
    (ae_restrict_mem measurableSet_Ioc).mono he
  rw [lintegral_congr_ae hg]
  exact minorant (hi.div_const c)

def firstPiece := primitive (-1.96) 1.428 (-0.0361) 0 0.0361 0 (3/20)
def secondPiece := primitive (-1.96) 1.988 (-0.0841) 0.0009 0.0004 (3/20) (7/20)
def thirdPiece := primitive 0 0 0 0.085264 0.085264 (7/20) (1/2)

theorem first_integral :
    ENNReal.ofReal (firstPiece / c) ≤ ∫⁻ x in Ioc (0:ℝ) (3/20), pair x := by
  apply piece _ _ _ _ _ (Or.inr rfl) (by norm_num) (by norm_num)
  intro x hx
  have hx' := hx.1
  have h₁ := hx.2
  have h₂ : x ≤ 1/2 := by linarith
  rw [pair_expansion hx' h₂,numerator hx' h₂,
    ramp_pos (show 0 ≤ 7/20 - x by linarith),ramp_pos (sub_nonneg.mpr h₁)]
  have hp : 0 < 1 - x := by linarith
  unfold poly
  congr 2
  field_simp
  ring

theorem second_integral :
    ENNReal.ofReal (secondPiece / c) ≤ ∫⁻ x in Ioc (3/20:ℝ) (7/20), pair x := by
  apply piece _ _ _ _ _ (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  intro x hx
  have h₁ := hx.2
  have hx' : 0 < x := by linarith [hx.1]
  have h₂ : x ≤ 1/2 := by linarith
  rw [pair_expansion hx' h₂,numerator hx' h₂,ramp_pos (sub_nonneg.mpr h₁),
    ramp_neg (sub_nonpos.mpr hx.1.le)]
  have hp : 0 < 1 - x := by linarith
  unfold poly
  congr 2
  field_simp
  ring

theorem third_integral :
    ENNReal.ofReal (thirdPiece / c) ≤ ∫⁻ x in Ioc (7/20:ℝ) (1/2), pair x := by
  apply piece _ _ _ _ _ (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  intro x hx
  have hx' : 0 < x := by linarith [hx.1]
  rw [pair_expansion hx' hx.2,numerator hx' hx.2,ramp_neg (sub_nonpos.mpr hx.1.le),
    ramp_neg (show 3/20 - x ≤ 0 by linarith [hx.1])]
  have hp : 0 < 1 - x := by linarith [hx.2]
  unfold poly
  congr 2
  field_simp
  ring

theorem pieces_sum : firstPiece / c + secondPiece / c + thirdPiece / c ≤ massV 1 := by
  have hn : 0 ≤ massV 1 := ENNReal.toReal_nonneg
  apply (ENNReal.ofReal_le_ofReal_iff hn).mp
  rw [mass_eq, ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0:ℝ) ≤ 7/20)
    (by norm_num : (7/20:ℝ) ≤ 1/2), lintegral_union measurableSet_Ioc
    (Ioc_disjoint_Ioc_of_le le_rfl), ← Ioc_union_Ioc_eq_Ioc
    (by norm_num : (0:ℝ) ≤ 3/20) (by norm_num : (3/20:ℝ) ≤ 7/20),
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  exact ENNReal.ofReal_add_le.trans
    (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add first_integral second_integral))
      third_integral)

private theorem log_five {x a b : ℝ} (hx : 0 ≤ x) (hu : x < 1)
    (he : (1+x)/(1-x) = a)
    (hb : b ≤ 2*(x + x^3/3 + x^5/5 + x^7/7 + x^9/9)) :
    b ≤ log a := by
  have h := Real.sum_range_le_log_div hx hu 5
  rw [he] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [hb,h]

private theorem log0 : 0.162518929 ≤ log (20/17) :=
  log_five (x := 3/37) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem log1 : 0.847289035 ≤ log (7/3) :=
  log_five (x := 2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem log2 : 0.268263986 ≤ log (17/13) :=
  log_five (x := 2/15) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem log3 : 0.356674942 ≤ log (10/7) :=
  log_five (x := 3/17) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem log4 : 0.262364264 ≤ log (13/10) :=
  log_five (x := 3/23) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem numerical : 0.83157927 ≤ firstPiece / c + secondPiece / c + thirdPiece / c := by
  norm_num [firstPiece,secondPiece,thirdPiece,primitive,c]
  linarith only [log0,log1,log2,log3,log4]

end SpectralChen.Endpoint.Pair

namespace SpectralChen.Endpoint


theorem massV_two : 0.83157927 ≤ massV 1 := Pair.numerical.trans Pair.pieces_sum

theorem table_of_three (h₁ : third ≤ 0.08448049) (h₂ : high ≤ 0.04311362)
    (h₃ : 0.252419037 ≤ massV 2) : Table :=
  ⟨h₁,h₂,le_trans (by norm_num) massV_two,h₃⟩

end SpectralChen.Endpoint
end
end
