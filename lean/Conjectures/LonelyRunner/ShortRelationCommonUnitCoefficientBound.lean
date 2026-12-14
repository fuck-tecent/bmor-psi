import Mathlib

noncomputable section
namespace UnitBound
open Finset Matrix
open scoped Classical Matrix

abbrev J := Fin 2 ⊕ Fin 9
abbrev Vec := J → ℤ
abbrev Rows := Matrix (Fin 9) J ℤ
def block (H : Rows) (r s : Vec) : Matrix J J ℤ :=
  Matrix.of (Sum.elim ![r,s] (fun i => H i))
def sqLen (x : Vec) : ℤ := x ⬝ᵥ x
def area (x y : Vec) : ℤ := sqLen x * sqLen y - (x ⬝ᵥ y)^2
def onLine {p : ℕ} (u : J → ZMod p) (x : Vec) : Prop :=
  ∃ c : ZMod p, ∀ i, (x i : ZMod p) = c * u i
def Target {p : ℕ} (u : J → ZMod p) : Prop :=
  ∃ (U : ZMod p) (a : Vec), U ≠ 0 ∧
  (∀ i, a i ≠ 0 ∧ u i = (a i : ZMod p) * U) ∧
  (∑ i, (a i).natAbs) ^ 2 ≤ 575029477442178 * p

-- The last nine rows determine a primitive plane. A mixed block determinant
-- gives its area without summing over all two-column minors.
theorem mixed (H : Rows) (x y : Vec)
    (hx : ∀ i, H i ⬝ᵥ x = 0) (hy : ∀ i, H i ⬝ᵥ y = 0) (r s : Vec) :
    (block H r s).det * (block H x y).det =
    ((r ⬝ᵥ x)*(s ⬝ᵥ y) - (r ⬝ᵥ y)*(s ⬝ᵥ x)) * (H * Hᵀ).det := by
  let D : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j => (![r,s] i : Vec) ⬝ᵥ ![x,y] j
  let E : Matrix (Fin 2) (Fin 9) ℤ :=
    Matrix.of fun i j => (![r,s] i : Vec) ⬝ᵥ H j
  have he : block H r s * (block H x y)ᵀ = fromBlocks D E 0 (H * Hᵀ) := by
    ext i j
    cases i with
    | inl i => cases j <;> rfl
    | inr i =>
      cases j with
      | inl j =>
        change H i ⬝ᵥ ![x,y] j = (0:ℤ)
        fin_cases j
        · exact hx i
        · exact hy i
      | inr j => rfl
  have h := congrArg Matrix.det he
  rw [det_mul,det_transpose,det_fromBlocks_zero₂₁,det_fin_two D] at h
  exact h

theorem gram_pos {H : Rows} {r s : Vec} (hd : (block H r s).det ≠ 0) :
    0 < (H * Hᵀ).det := by
  let B := block H r s
  have hn : Bᵀ.det ≠ 0 := by rwa [det_transpose]
  have hin : Function.Injective B.vecMul := by
    intro a b he
    apply Matrix.mulVec_injective_of_det_ne_zero hn
    simpa only [mulVec_transpose] using he
  have h := (Matrix.PosDef.mul_conjTranspose_self B hin).submatrix
    (show Function.Injective (Sum.inr : Fin 9 → J) from Sum.inr_injective)
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.det_pos

theorem area_eq {H : Rows} {r s x y : Vec} (hd : (block H r s).det ≠ 0)
    (hx : block H r s *ᵥ x = Pi.single (Sum.inl 0) (1:ℤ))
    (hy : block H r s *ᵥ y = Pi.single (Sum.inl 1) (block H r s).det) :
    area x y = (H * Hᵀ).det := by
  have h1 : r ⬝ᵥ x = 1 := (congrFun hx (Sum.inl 0)).trans (Pi.single_eq_same _ _)
  have h2 : s ⬝ᵥ y = (block H r s).det :=
    (congrFun hy (Sum.inl 1)).trans (Pi.single_eq_same _ _)
  have h3 : r ⬝ᵥ y = 0 := (congrFun hy (Sum.inl 0)).trans (Pi.single_eq_of_ne (by decide) _)
  have h4 (i) : H i ⬝ᵥ x = 0 :=
    (congrFun hx (Sum.inr i)).trans (Pi.single_eq_of_ne (by intro hh; cases hh) _)
  have h5 (i) : H i ⬝ᵥ y = 0 :=
    (congrFun hy (Sum.inr i)).trans (Pi.single_eq_of_ne (by intro hh; cases hh) _)
  have hm := mixed H x y h4 h5 r s
  rw [h1,h2,h3,one_mul,zero_mul,sub_zero] at hm
  have hc := mul_left_cancel₀ hd hm
  have hg := mixed H x y h4 h5 x y
  rw [hc,dotProduct_comm y x,← sq (x ⬝ᵥ y)] at hg
  exact (mul_right_cancel₀ (gram_pos hd).ne' hg).symm

def re : J ≃ Fin 11 := finSumFinEquiv

theorem completion {p : ℕ} [Fact p.Prime] {H : Rows}
    (hi : LinearIndependent (ZMod p) (fun i j => (H i j : ZMod p))) :
    ∃ r s : Vec, ((block H r s).det : ZMod p) ≠ 0 := by
  have hdim : Module.finrank (ZMod p) (J → ZMod p) = 11 := by
    simp only [Module.finrank_pi, J, Fintype.card_sum, Fintype.card_fin]
  obtain ⟨s,hs⟩ := exists_linearIndependent_cons_of_lt_finrank hi (by omega)
  obtain ⟨r,hr⟩ := exists_linearIndependent_cons_of_lt_finrank hs (by omega)
  let R : Vec := fun j => (r j).val
  let S : Vec := fun j => (s j).val
  refine ⟨R,S,?_⟩
  rw [Int.cast_det,← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det,← linearIndependent_row_iff_isUnit]
  have hrow : ((block H R S).map (fun x => (x:ZMod p))).row =
      Fin.cons r (Fin.cons s (fun i j => (H i j : ZMod p))) ∘ re := by
    funext i j
    cases i with
    | inl i =>
      fin_cases i
      · change (((r j).val:ℤ):ZMod p) = r j
        rw [Int.cast_natCast,ZMod.natCast_zmod_val]
      · change (((s j).val:ℤ):ZMod p) = s j
        rw [Int.cast_natCast,ZMod.natCast_zmod_val]
    | inr i =>
      have he : re (Sum.inr i) = i.succ.succ := by
        apply Fin.ext
        change 2+i.val = i.val+1+1
        omega
      rw [Function.comp_apply,he,Fin.cons_succ,Fin.cons_succ]
      rfl
  rw [hrow]
  exact hr.comp re re.injective


private theorem block_first (H : Rows) (r s t : Vec) :
    (block H r s).updateRow (Sum.inl 0) t = block H t s := by
  ext i j
  rcases i with i | i
  · fin_cases i <;> simp [Matrix.updateRow_apply, block]
  · simp [Matrix.updateRow_apply, block]

private theorem primitive_first (H : Rows) (s : Vec) :
    ∃ R : Vec, ∀ t : Vec, (block H R s).det ∣ (block H t s).det := by
  let F : Vec →ₗ[ℤ] ℤ :=
    (LinearMap.proj (Sum.inl 0 : J)).comp (Matrix.cramer (block H s s)ᵀ)
  have hF (t : Vec) : F t = (block H t s).det := by
    simp only [F, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Matrix.cramer_transpose_apply, block_first]
  let I : Ideal ℤ := LinearMap.range F
  have hm : Submodule.IsPrincipal.generator I ∈ LinearMap.range F :=
    Submodule.IsPrincipal.generator_mem I
  obtain ⟨R,hR⟩ := LinearMap.mem_range.mp hm
  refine ⟨R,fun t => ?_⟩
  rw [← hF R, ← hF t, hR]
  exact (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp
    (LinearMap.mem_range.mpr ⟨t,rfl⟩)

theorem basis_pair {p : ℕ} [Fact p.Prime] {H : Rows} {r s : Vec}
    (h : ((block H r s).det : ZMod p) ≠ 0) :
    ∃ R x y : Vec, let B := block H R s;
      (B.det : ZMod p) ≠ 0 ∧ B *ᵥ x = Pi.single (Sum.inl 0) (1:ℤ) ∧
      B *ᵥ y = Pi.single (Sum.inl 1) B.det := by
  obtain ⟨R,hR⟩ := primitive_first H s
  let B := block H R s
  have hpB : (B.det : ZMod p) ≠ 0 := by
    intro hz
    obtain ⟨k,hk⟩ := hR r
    change (block H r s).det = B.det * k at hk
    apply h
    rw [hk,Int.cast_mul,hz,zero_mul]
  have hB : B.det ≠ 0 := by
    intro hz
    exact hpB (by rw [hz,Int.cast_zero])
  let e : Vec := Pi.single (Sum.inl 0) 1
  let f : Vec := Pi.single (Sum.inl 1) 1
  have hd (i : J) : B.det ∣ B.cramer e i := by
    rw [Matrix.cramer_eq_adjugate_mulVec]
    unfold e
    rw [Matrix.mulVec_single_one]
    change B.det ∣ B.adjugate i (Sum.inl 0)
    rw [Matrix.adjugate_apply]
    unfold B
    rw [block_first]
    exact hR _
  have hd' : ∀ i : J, ∃ z : ℤ, B.cramer e i = B.det * z := hd
  choose x hx using hd'
  have hxe : B.cramer e = B.det • x := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    exact hx i
  refine ⟨R,x,B.cramer f,hpB,?_,?_⟩
  · change B *ᵥ x = e
    have ht := Matrix.mulVec_cramer B e
    rw [hxe,Matrix.mulVec_smul] at ht
    funext i
    have hi := congrFun ht i
    simp only [Pi.smul_apply,smul_eq_mul] at hi
    exact mul_left_cancel₀ hB hi
  · change B *ᵥ B.cramer f = Pi.single (Sum.inl 1) B.det
    rw [Matrix.mulVec_cramer]
    unfold f
    rw [← Pi.single_smul',smul_eq_mul,mul_one]

private theorem red_sq (v : Vec) : sqLen v = ∑ i, v i ^ 2 := by
  simp only [sqLen, dotProduct, sq]

private theorem red_nonneg (v : Vec) : 0 ≤ sqLen v := by
  rw [red_sq]
  exact sum_nonneg fun i _ => sq_nonneg _

private theorem red_swap (v w : Vec) : area w v = area v w := by
  unfold area
  rw [dotProduct_comm w v, mul_comm (sqLen w)]

private theorem red_plus (v w : Vec) :
    area v (w + v) = area v w ∧ sqLen (w + v) = sqLen w + sqLen v + 2 * (v ⬝ᵥ w) := by
  unfold area sqLen
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm w v]
  constructor <;> ring

private theorem red_minus (v w : Vec) :
    area v (w - v) = area v w ∧ sqLen (w - v) = sqLen w + sqLen v - 2 * (v ⬝ᵥ w) := by
  unfold area sqLen
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm w v]
  constructor <;> ring

private theorem red_onLine {p : ℕ} {u : J → ZMod p} {v w : Vec}
    (hv : onLine u v) (hw : onLine u w) : onLine u (w + v) ∧ onLine u (w - v) := by
  obtain ⟨c,hc⟩ := hv
  obtain ⟨d,hd⟩ := hw
  constructor
  · refine ⟨d+c, fun i => ?_⟩
    rw [Pi.add_apply, Int.cast_add, hd, hc, add_mul]
  · refine ⟨d-c, fun i => ?_⟩
    rw [Pi.sub_apply, Int.cast_sub, hd, hc, sub_mul]

private theorem red_min {p : ℕ} {u : J → ZMod p} {x y : Vec}
    (hx : onLine u x) (hy : onLine u y) :
    ∃ v w : Vec, onLine u v ∧ onLine u w ∧ area v w = area x y ∧ sqLen v ≤ sqLen w ∧
      ∀ z : Vec, onLine u z → area v z = area v w → sqLen w ≤ sqLen z := by
  let P (n : ℕ) := ∃ v w : Vec, onLine u v ∧ onLine u w ∧ area v w = area x y ∧
    sqLen v ≤ sqLen w ∧ (sqLen v + sqLen w).toNat = n
  have hpair (v w : Vec) (hv : onLine u v) (hw : onLine u w)
      (he : area v w = area x y) : P (sqLen v + sqLen w).toNat := by
    rcases le_total (sqLen v) (sqLen w) with h|h
    · exact ⟨v,w,hv,hw,he,h,rfl⟩
    · exact ⟨w,v,hw,hv,(red_swap v w).trans he,h,by rw [add_comm]⟩
  have hex : ∃ n, P n := ⟨_,hpair x y hx hy rfl⟩
  obtain ⟨v,w,hv,hw,he,hle,hmin⟩ := Nat.find_spec hex
  refine ⟨v,w,hv,hw,he,hle,?_⟩
  intro z hz hez
  have h := Nat.find_min' hex (hpair v z hv hz (hez.trans he))
  rw [← hmin] at h
  have hv0 := red_nonneg v
  have hz0 := red_nonneg z
  omega

private theorem red_vector {p : ℕ} {u : J → ZMod p} {x y : Vec}
    (hx : onLine u x) (hy : onLine u y) (hpos : 0 < area x y) :
    ∃ v : Vec, onLine u v ∧ 0 < sqLen v ∧ 3 * (sqLen v)^2 ≤ 4 * area x y := by
  obtain ⟨v,w,hv,hw,he,hle,hmin⟩ := red_min hx hy
  have hv0 := red_nonneg v
  have hvp : 0 < sqLen v := by
    by_contra! h
    have hz : sqLen v = 0 := le_antisymm h hv0
    rw [← he, area, hz, zero_mul] at hpos
    linarith only [hpos, sq_nonneg (v ⬝ᵥ w)]
  refine ⟨v,hv,hvp,?_⟩
  obtain ⟨hp,hm⟩ := red_onLine hv hw
  have hp' := hmin (w + v) hp (red_plus v w).1
  have hm' := hmin (w - v) hm (red_minus v w).1
  rw [(red_plus v w).2] at hp'
  rw [(red_minus v w).2] at hm'
  have hpair := mul_nonneg (by linarith only [hp'] : 0 ≤ sqLen v + 2 * (v ⬝ᵥ w))
    (by linarith only [hm'] : 0 ≤ sqLen v - 2 * (v ⬝ᵥ w))
  rw [← he, area]
  linarith only [hpair, mul_le_mul_of_nonneg_left hle hv0]

private theorem red_numeric {p : ℕ} {L : ℤ} (hL : 0 < L)
    (hb : 3 * L^2 ≤ 4 * ((p:ℤ)^2 * 1083^9)) :
    11 * L ≤ 575029477442178 * (p:ℤ) := by
  apply (sq_le_sq₀ (by positivity : 0 ≤ 11 * L)
    (by positivity : 0 ≤ 575029477442178 * (p:ℤ))).mp
  linarith only [hb]

private theorem red_cauchy (v : Vec) :
    ((∑ i, (v i).natAbs : ℕ) : ℤ)^2 ≤ 11 * sqLen v := by
  have hc : ((univ : Finset J).card : ℤ) = 11 := by norm_num only [J,card_univ,Fintype.card_sum,Fintype.card_fin]
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |v i|)
  simpa only [Nat.cast_sum, Int.natCast_natAbs, sq_abs, red_sq, hc] using h

theorem reduce_small {p : ℕ} [Fact p.Prime] {u : J → ZMod p} (hu : ∀ i, u i ≠ 0)
    (hp : 575029477442178 < 11*p) {x y : Vec} (hx : onLine u x) (hy : onLine u y)
    (hpos : 0 < area x y) (hb : area x y ≤ (p:ℤ)^2*1083^9) : Target u := by
  obtain ⟨v, hv, hposv, hred⟩ := red_vector hx hy hpos
  have hlen := red_numeric (p := p) hposv
    (hred.trans (mul_le_mul_of_nonneg_left hb (by norm_num)))
  have hpi : 575029477442178 < 11 * (p:ℤ) := by exact_mod_cast hp
  have hp0 : (0:ℤ) < p := by linarith only [hpi]
  have hlt : sqLen v < (p:ℤ)^2 := by
    linarith only [hlen, mul_lt_mul_of_pos_right hpi hp0]
  obtain ⟨c,hc⟩ := hv
  have hc0 : c ≠ 0 := by
    intro hz
    have hd : (p:ℤ)^2 ∣ sqLen v := by
      rw [red_sq]
      refine Finset.dvd_sum fun i _ => pow_dvd_pow_of_dvd ?_ 2
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) p).mp
      rw [hc, hz, zero_mul]
    exact (not_le.mpr hlt) (Int.le_of_dvd hposv hd)
  refine ⟨c⁻¹,v,inv_ne_zero hc0,?_,?_⟩
  · intro i
    constructor
    · intro hi
      have hn := mul_ne_zero hc0 (hu i)
      apply hn
      rw [← hc i, hi, Int.cast_zero]
    · rw [hc i, mul_comm c, mul_assoc, mul_inv_cancel₀ hc0, mul_one]
  · exact_mod_cast (red_cauchy v).trans hlen


def red {p : ℕ} (x : Vec) : J → ZMod p := fun i => x i

theorem lift_mod {p : ℕ} [Fact p.Prime] {H : Rows} {r s x y : Vec}
    (h : ((block H r s).det : ZMod p) ≠ 0)
    (hx : block H r s *ᵥ x = Pi.single (Sum.inl 0) (1:ℤ))
    (hy : block H r s *ᵥ y = Pi.single (Sum.inl 1) (block H r s).det)
    {u : J → ZMod p} (hu : ∀ i, (∑ j, (H i j : ZMod p)*u j) = 0) :
    ∃ a b : ZMod p, ∀ i, u i = a*(x i : ZMod p)+b*(y i : ZMod p) := by
  let B := block H r s
  let M := B.map (fun t => (t:ZMod p))
  have hm : M.det ≠ 0 := by rwa [Int.cast_det] at h
  let a := (M *ᵥ u) (Sum.inl 0)
  let b := (M *ᵥ u) (Sum.inl 1) / (B.det:ZMod p)
  have mapped (z : Vec) (i : J) : (M *ᵥ red z) i = ((B *ᵥ z) i : ZMod p) := by
    simp only [M, mulVec,dotProduct, Matrix.map_apply,red,Int.cast_sum,Int.cast_mul]
  have ht : u = a • red x + b • red y := by
    apply Matrix.mulVec_injective_of_det_ne_zero hm
    rw [mulVec_add,mulVec_smul,mulVec_smul]
    funext i
    rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mapped,mapped]
    change B *ᵥ x = _ at hx
    change B *ᵥ y = _ at hy
    rw [hx,hy]
    rcases i with i|i
    · fin_cases i
      · simp [a]
      · have hd : (B.det:ZMod p) ≠ 0 := h
        simp [b,B,div_mul_cancel₀ _ h]
    · simp only [Pi.single_eq_of_ne (show (Sum.inr i : J) ≠ Sum.inl 0 by intro hn; cases hn),
        Pi.single_eq_of_ne (show (Sum.inr i : J) ≠ Sum.inl 1 by intro hn; cases hn),Int.cast_zero,mul_zero,zero_add]
      exact hu i
  exact ⟨a,b,fun i => congrFun ht i⟩

-- Take a basis of the pullback of the prescribed line, of index p.
private theorem restrict_one {p : ℕ} [Fact p.Prime] {u : J → ZMod p} {x y : Vec}
    {a b : ZMod p} (ha : a ≠ 0) (he : ∀ i, u i = a*(x i : ZMod p)+b*(y i : ZMod p)) :
    ∃ v w : Vec, onLine u v ∧ onLine u w ∧ area v w = (p:ℤ)^2 * area x y := by
  let k : ℤ := (b/a).val
  have hk : (k:ZMod p) = b/a := by rw [show k = ((b/a).val:ℤ) from rfl,Int.cast_natCast,ZMod.natCast_zmod_val]
  refine ⟨x + k • y, (p:ℤ) • y, ⟨a⁻¹,?_⟩, ⟨0,?_⟩,?_⟩
  · intro i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul,hk,he i]
    field_simp
  · intro i
    simp only [Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]
  · unfold area sqLen
    simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      dotProduct_comm y x]
    ring

theorem restrict_line {p : ℕ} [Fact p.Prime] {u : J → ZMod p} (hu : ∀ i, u i ≠ 0)
    {x y : Vec} (he : ∃ a b : ZMod p, ∀ i, u i = a*(x i : ZMod p)+b*(y i : ZMod p)) :
    ∃ v w : Vec, onLine u v ∧ onLine u w ∧ area v w = (p:ℤ)^2 * area x y := by
  obtain ⟨a,b,h⟩ := he
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hz => hu (Sum.inl 0) (by rw [h,ha,hz,zero_mul,zero_mul,zero_add])
    rw [← red_swap x y]
    exact restrict_one hb (b:=a) (fun i => by rw [h,add_comm])
  exact restrict_one ha h


private theorem cost_pair {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    x.valMinAbs.natAbs + (x + ((p / 2 : ℕ) : ZMod p)).valMinAbs.natAbs ≤
      (p + 1) / 2 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hx := x.val_lt
  have he := ZMod.val_natCast_of_lt (show p / 2 < p by omega)
  rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.valMinAbs_natAbs_eq_min]
  by_cases h : x.val + (((p / 2 : ℕ) : ZMod p)).val < p
  · rw [ZMod.val_add_of_lt h]
    omega
  · rw [ZMod.val_add_of_le (le_of_not_gt h)]
    omega

private theorem cost_sum {p : ℕ} [Fact p.Prime] {v : ZMod p} (hv : v ≠ 0) :
    4 * (∑ l : ZMod p, (l * v).valMinAbs.natAbs) ≤ p * (p + 1) := by
  let f := fun x : ZMod p => x.valMinAbs.natAbs
  let d : ZMod p := ((p / 2 : ℕ) : ZMod p)
  have hm : (∑ l : ZMod p, f (l * v)) = ∑ l : ZMod p, f l :=
    Equiv.sum_comp (Equiv.mulRight₀ v hv) f
  have hd : (∑ l : ZMod p, f (l + d)) = ∑ l : ZMod p, f l :=
    Equiv.sum_comp (Equiv.addRight d) f
  have h : (∑ l : ZMod p, (f l + f (l + d))) ≤
      ∑ _l : ZMod p, (p + 1) / 2 :=
    Finset.sum_le_sum fun l _ => cost_pair l
  rw [Finset.sum_add_distrib, hd, Finset.sum_const, card_univ, ZMod.card,
    smul_eq_mul] at h
  change 4 * (∑ l : ZMod p, f (l * v)) ≤ p * (p + 1)
  rw [hm]
  have hdiv := Nat.mul_le_mul_left p (Nat.div_mul_le_self (p + 1) 2)
  linarith only [h, hdiv]

theorem low {p : ℕ} [Fact p.Prime] {u : J → ZMod p} (hu : ∀ i, u i ≠ 0)
    (hp : 10^12 ≤ p) (h : 11*p ≤ 575029477442178) : Target u := by
  let f := fun l : ZMod p => ∑ i : J, (l * u i).valMinAbs.natAbs
  have hall : 4 * (∑ l : ZMod p, f l) ≤ 11 * (p * (p + 1)) := by
    dsimp only [f]
    rw [Finset.sum_comm, Finset.mul_sum]
    calc
      _ ≤ ∑ _i : J, p * (p + 1) := Finset.sum_le_sum fun i _ => cost_sum (hu i)
      _ = _ := by
        rw [Finset.sum_const, card_univ, smul_eq_mul,
          show Fintype.card J = 11 by simp only [J,Fintype.card_sum,Fintype.card_fin]]
  have hex : ∃ l : ZMod p, l ≠ 0 ∧ f l ≤ 3*p := by
    by_contra! hbad
    let R := (univ : Finset (ZMod p)).erase 0
    have hl : R.card * (3*p) ≤ ∑ l : ZMod p, f l := by
      calc
        _ = ∑ _l ∈ R, 3*p := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ l ∈ R, f l :=
          Finset.sum_le_sum fun l hl => (hbad l (mem_erase.mp hl).1).le
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ R)
    have hr : R.card + 1 = p := by
      simpa only [R, card_univ, ZMod.card] using
        Finset.card_erase_add_one (mem_univ (0 : ZMod p))
    have hrp : (R.card + 1) * p = p * p := congrArg (· * p) hr
    have hp' : 24 ≤ p := by omega
    linarith only [hl, hall, hrp, Nat.mul_le_mul_right p hp', hp']
  obtain ⟨l, hl, hf⟩ := hex
  refine ⟨l⁻¹, fun i => (l * u i).valMinAbs, inv_ne_zero hl, ?_, ?_⟩
  · intro i
    have he := ZMod.coe_valMinAbs (l * u i)
    constructor
    · intro hz
      dsimp only at hz
      rw [hz, Int.cast_zero] at he
      exact mul_ne_zero hl (hu i) he.symm
    · rw [he, mul_comm l, mul_assoc, mul_inv_cancel₀ hl, mul_one]
  · change (f l)^2 ≤ _
    refine (Nat.pow_le_pow_left hf 2).trans ?_
    linarith only [Nat.mul_le_mul_right p h, Nat.zero_le (p^2)]

private theorem gram_real (A : Matrix (Fin 9) (Fin 9) ℝ) (ha : A.PosSemidef)
    (ht : A.trace ≤ 9 * 1083) : A.det ≤ (1083 : ℝ)^9 := by
  let a := ha.isHermitian.eigenvalues
  have ht' : (∑ i, a i) ≤ 9 * 1083 := by
    rw [ha.isHermitian.trace_eq_sum_eigenvalues] at ht
    simpa [a] using ht
  have he : (∑ i, (a i / 1083 - 1)) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    linarith only [ht']
  calc
    A.det = ∏ i, a i := by simpa [a] using ha.isHermitian.det_eq_prod_eigenvalues
    _ ≤ ∏ i, (1083 * Real.exp (a i / 1083 - 1)) := by
      refine Finset.prod_le_prod₀ (fun i _ => ha.eigenvalues_nonneg i) ?_
      intro i _
      linarith only [Real.add_one_le_exp (a i / 1083 - 1)]
    _ ≤ (1083 : ℝ)^9 := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin,
        ← Real.exp_sum]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr he)

theorem gram_bound (H : Rows) (hs : ∀ i, ∑ j, H i j ^ 2 ≤ (1083 : ℤ)) :
    (H * Hᵀ).det ≤ (1083 : ℤ)^9 := by
  let B : Matrix (Fin 9) J ℝ := H.map fun z => (z : ℝ)
  have ha : (B * Bᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial B]
    exact Matrix.posSemidef_self_mul_conjTranspose B
  have ht : (B * Bᵀ).trace ≤ 9 * 1083 := by
    change (∑ i, (B * Bᵀ) i i) ≤ _
    calc
      _ ≤ ∑ _i : Fin 9, (1083 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi : (∑ j, (H i j : ℝ)^2) ≤ 1083 := by exact_mod_cast hs i
        simpa only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
          pow_two] using hi
      _ = _ := by simp
  apply (Int.cast_le (R := ℝ)).mp
  rw [Int.cast_det, Matrix.map_mul_intCast, Int.cast_pow, Int.cast_ofNat]
  exact gram_real _ ha ht


theorem bounded {p : ℕ} [Fact p.Prime] (hp : 10^12 ≤ p) {u : J → ZMod p}
    (hu : ∀ i, u i ≠ 0) (H : Rows)
    (hi : LinearIndependent (ZMod p) (fun i j => (H i j : ZMod p)))
    (hs : ∀ i, ∑ j, H i j ^ 2 ≤ (1083:ℤ))
    (he : ∀ i, (∑ j, (H i j : ZMod p)*u j) = 0) : Target u := by
  rcases le_or_gt (11*p) 575029477442178 with h|h
  · exact low hu hp h
  obtain ⟨r,s,hb⟩ := completion hi
  obtain ⟨R,x,y,hB,hx,hy⟩ := basis_pair hb
  have hd : (block H R s).det ≠ 0 := fun e => hB (by rw [e,Int.cast_zero])
  obtain ⟨v,w,hv,hw,ha⟩ := restrict_line hu (lift_mod hB hx hy he)
  rw [area_eq hd hx hy] at ha
  apply reduce_small hu h hv hw
  · rw [ha]
    have pp : 0 < p := by omega
    exact mul_pos (by positivity) (gram_pos hd)
  · rw [ha]
    exact mul_le_mul_of_nonneg_left (gram_bound H hs) (sq_nonneg _)

theorem length_bound (v : Fin 11 → ℤ) (hv : ∀ j, (v j).natAbs ≤ 19)
    (hc : (univ.filter fun j => v j ≠ 0).card ≤ 3) :
    (∑ j, v j ^ 2) ≤ 1083 := by
  let A := univ.filter fun j => v j ≠ 0
  calc
    _ = ∑ j ∈ A, v j ^ 2 := by
      symm
      apply Finset.sum_subset (filter_subset _ _)
      intro j hj hn
      have hz : v j = 0 := Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hj,h⟩)
      rw [hz, zero_pow (by decide : 2 ≠ 0)]
    _ ≤ ∑ _j ∈ A, (361:ℤ) := by
      refine sum_le_sum fun j _ => ?_
      have := hv j
      nlinarith [show -19 ≤ v j by omega, show v j ≤ 19 by omega]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      change A.card ≤ 3 at hc
      omega

theorem conclusion :
    ∀ (p : ℕ) (hprime : p.Prime), 10^12 ≤ p →
      letI : NeZero p := ⟨hprime.ne_zero⟩
      ∀ (u : Fin 11 → ZMod p), (∀ i, u i ≠ 0) →
        (∃ (h : Fin 9 → Fin 11 → ℤ),
          LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧
          ∀ i, (∀ j, (h i j).natAbs ≤ 19) ∧
            (univ.filter (fun j => h i j ≠ 0)).card ≤ 3 ∧
            (∑ j, (h i j : ZMod p) * u j) = 0) →
          ∃ (U : ZMod p) (a : Fin 11 → ℤ), U ≠ 0 ∧
            (∀ i, a i ≠ 0 ∧ u i = (a i : ZMod p) * U) ∧
            (∑ i, (a i).natAbs) ^ 2 ≤ 575029477442178 * p := by
  rintro p hp hn u hu ⟨h,hi,hrow⟩
  let : Fact p.Prime := ⟨hp⟩
  let H : Rows := Matrix.of fun i j => h i (re j)
  have hI : LinearIndependent (ZMod p) (fun i j => (H i j : ZMod p)) := by
    rw [Fintype.linearIndependent_iff] at hi ⊢
    intro c hc
    apply hi c
    funext k
    obtain ⟨j,rfl⟩ := re.surjective k
    have he := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at he ⊢
    exact he
  have hs (i) : (∑ j, H i j ^ 2) ≤ 1083 := by
    exact (Equiv.sum_comp re (fun j => h i j ^ 2)).le.trans
      (length_bound (h i) (hrow i).1 (hrow i).2.1)
  have he (i) : (∑ j, (H i j : ZMod p) * u (re j)) = 0 :=
    (Equiv.sum_comp re (fun j => (h i j : ZMod p) * u j)).trans (hrow i).2.2
  obtain ⟨U,a,hU,ha,ha'⟩ := bounded hn (u:=u ∘ re) (fun j => hu _) H hI hs he
  refine ⟨U,a ∘ re.symm,hU,?_,?_⟩
  · intro i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using ha (re.symm i)
  · simp only [Function.comp_apply]
    rw [Equiv.sum_comp re.symm (fun i => (a i).natAbs)]
    exact ha'

end UnitBound
end

theorem Conjectures.LonelyRunner.ShortRelationCommonUnitCoefficientBound : (by
  classical
  exact ∀ (p : ℕ) (hprime : p.Prime), 10 ^ 12 ≤ p →
    letI : NeZero p := ⟨hprime.ne_zero⟩
    ∀ (u : Fin 11 → ZMod p), (∀ i, u i ≠ 0) →
      let shortRows : Prop := ∃ (h : Fin 9 → Fin 11 → ℤ),
        LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧
        ∀ i, (∀ j, (h i j).natAbs ≤ 19) ∧
          (Finset.univ.filter (fun j => h i j ≠ 0)).card ≤ 3 ∧
          (∑ j, (h i j : ZMod p) * u j) = 0
      shortRows →
        ∃ (U : ZMod p) (a : Fin 11 → ℤ), U ≠ 0 ∧
          (∀ i, a i ≠ 0 ∧ u i = (a i : ZMod p) * U) ∧
          (∑ i, (a i).natAbs) ^ 2 ≤ 575029477442178 * p) := by
  exact UnitBound.conclusion
