import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ArchStep

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ColumnScales (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardBigVec

open Finset Module Filter MaynardReducedKernel MaynardReducedBasis MaynardLattice MaynardKernelArch
open MaynardArchDoubleCount MaynardArchStep MaynardArchRecurrence MaynardManyDirections
open scoped Classical

noncomputable section

variable {n k m θ : ℕ} {A B C T Z Y L H ε a γ : ℝ} {U : Matrix (Fin k) (Fin n) ℤ}

def short (hkn : k ≤ n) (θ : ℕ) (H B a : ℝ) (v : Vec n) : Prop :=
  ∃ b : Basis (Fin (n-k)) ℤ (tailRows hkn (θ:ℤ) v).mulVecLin.ker, IsReduced b ∧
    ∀ i, basisLength b i * H^a ≤ B

def pairConstant (m : ℕ) := ((1 + 2 * reductionConstant m)^2)^m

theorem pairConstant_pos (m : ℕ) : 0 < pairConstant m := by
  have hp := zero_lt_one.trans_le (reductionConstant_ge_one m)
  unfold pairConstant
  positivity

private theorem side_upper_sq (hC : 0 ≤ C) (hB : 0 < B) (hL : 0 < L) :
    (1+C*B/L)^2 ≤ (1+C)^2 * (rangeFactor B L)^2 := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [add_mul,one_mul,mul_div_assoc]
  exact add_le_add (le_max_left ..) (mul_le_mul_of_nonneg_left (le_max_right ..) hC)

private theorem factor_sq (hZ : 0 < Z) (hY : 0 < Y) (hB : 0 < B)
    (hZL : Z ≤ L) (hZY : Z*Y ≤ B*B) :
    (rangeFactor B L)^2 ≤ B*B/(Z*Y) * rangeFactor Y L := by
  have hL := hZ.trans_le hZL
  by_cases h : B ≤ L
  · rw [rangeFactor,max_eq_left ((div_le_one hL).mpr h),one_pow]
    exact one_le_mul_of_one_le_of_one_le ((one_le_div (by positivity)).mpr hZY) (le_max_left ..)
  rw [rangeFactor,max_eq_right ((one_le_div hL).mpr (le_of_not_ge h)),sq]
  calc
    _ ≤ B/Z * (B/L) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hB.le hZ hZL) (by positivity)
    _ = B*B/(Z*Y) * (Y/L) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)

private theorem long_side (hC : 0 ≤ C) (hB : 0 < B) (hL : 0 < L)
    (hZ : 0 < Z) (hY : 0 < Y) (hT : 1 ≤ T) (hbig : B ≤ L*T) :
    (1+C*B/L)^2 ≤ (1+C)^2 * (B*B/(Z*Y)) * rangeFactor Y L * (T^2 * (Z*Y/(B*B))) := by
  have hr : rangeFactor B L ≤ T :=
    max_le hT ((div_le_iff₀ hL).mpr (by rw [mul_comm]; exact hbig))
  have hr' := zero_le_one.trans (le_max_left 1 (B/L))
  apply (side_upper_sq hC hB hL).trans
  calc
    _ ≤ (1+C)^2 * T^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr' hr 2) (sq_nonneg _)
    _ ≤ (1+C)^2 * T^2 * rangeFactor Y L := le_mul_of_one_le_right (by positivity) (le_max_left ..)
    _ = _ := by field_simp

private theorem product_factor (z : Fin m → ℝ) (hp : ∀ j, 0 < z j) (hs : Monotone z)
    (u : Fin m) :
    (∏ j, rangeFactor (z u) (z j)) = (z u)^u.val / ∏ j ∈ Iio u, z j := by
  rw [← prod_erase_mul univ _ (mem_univ u),prefix_product z hp hs,
    show rangeFactor (z u) (z u) = 1 from max_eq_left ((div_le_one (hp u)).mpr le_rfl),mul_one]

private theorem product_exception (w f : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, w i ≤ f i) (j : Fin m) (hj : w j ≤ f j * T) :
    (∏ i, w i) ≤ (∏ i, f i) * T := by
  rw [← prod_erase_mul univ w (mem_univ j),← prod_erase_mul univ f (mem_univ j),mul_assoc]
  exact mul_le_mul (prod_le_prod₀ (fun i _ => hw i) (fun i _ => hf i)) hj (hw j)
    (prod_nonneg (fun i _ => (hw i).trans (hf i)))


theorem pair_count {b : Basis (Fin m) ℤ U.mulVecLin.ker} (hb : IsReduced b)
    (i u : Fin m) (hi : i.val = 0) (hB : 0 < B) (hT : 1 ≤ T)
    (hZY : basisLength b i * basisLength b u ≤ B*B)
    (hbig : ∃ j, B ≤ basisLength b j * T) :
    ((points U B).card:ℝ)^2 ≤
      pairConstant m * T^2 * (basisLength b i * basisLength b u / (B*B)) * (B*B)^m *
        (basisLength b u ^ u.val / (∏ j ∈ Iio u, basisLength b j) /
          (basisLength b i * basisLength b u)^m) := by
  let Z := basisLength b i
  let Y := basisLength b u
  let C := 2*reductionConstant m
  let w := fun j => (1+C*B/basisLength b j)^2
  let f := fun j => (1+C)^2 * (B*B/(Z*Y)) * rangeFactor Y (basisLength b j)
  have hZ : 0 < Z := basisLength_pos b _
  have hY : 0 < Y := basisLength_pos b _
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (zero_le_one.trans (reductionConstant_ge_one _))
  have hprod : ((points U B).card:ℝ)^2 ≤ ∏ j, w j := by
    unfold w
    rw [prod_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (points_card_product hb hB.le) 2
  have hf (j) : w j ≤ f j := by
    have hz : Z ≤ basisLength b j := hb.sorted (Fin.le_def.mpr (by omega))
    apply (side_upper_sq hC hB (basisLength_pos b j)).trans
    unfold f
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (factor_sq hZ hY hB hz hZY) (sq_nonneg _)
  obtain ⟨j,hj⟩ := hbig
  apply hprod.trans
  apply (product_exception w f (fun _ => sq_nonneg _) hf j
    (long_side hC hB (basisLength_pos b j) hZ hY hT hj)).trans_eq
  have he : (∏ j, f j) =
      ((1+C)^2)^m * ((B*B)^m/(Z*Y)^m) *
        (Y^u.val / ∏ j ∈ Iio u, basisLength b j) := by
    unfold f Y
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_pow,div_pow,
      product_factor _ (basisLength_pos b) hb.sorted u]
  rw [he]
  unfold pairConstant C Z Y
  ring


theorem reference_absorb {G D : ℝ} (hG : 0 < G) (hD : 0 < D) (hγ : 0 < γ) :
    ∀ᶠ H : ℝ in atTop,
      D * (1+Real.log (H^5))^2 * growth G (4*(H^5)^2) ≤ H^γ := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop 2 (half_pos hγ)).bound
    (show 0 < 1/(36*D) by positivity)
  have ht : Tendsto (fun H : ℝ => 4*(H^5)^2) atTop atTop :=
    ((tendsto_pow_atTop (n:=2) (by omega)).comp
      (tendsto_pow_atTop (n:=5) (by omega))).const_mul_atTop (by norm_num)
  filter_upwards [hsmall,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    ht.eventually (growth_subpower hG (show 0 < γ/22 by positivity)),
    eventually_ge_atTop (4:ℝ)] with H hs hlog hgr hH
  have hp : 0 < H := by linarith
  have hlog' := zero_lt_one.trans_le hlog
  have h₁ : D * (1+Real.log (H^5))^2 ≤ H^(γ/2) := by
    change ‖Real.log H ^ (2:ℝ)‖ ≤ 1/(36*D)*‖H^(γ/2)‖ at hs
    rw [Real.rpow_two,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hs
    rw [Real.log_pow]
    calc
      _ ≤ D * (6*Real.log H)^2 := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        push_cast
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 36*D * (Real.log H)^2 := by ring
      _ ≤ 36*D * (1/(36*D) * H^(γ/2)) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by field_simp
  have h₂ : growth G (4*(H^5)^2) ≤ H^(γ/2) := by
    have hh : 4*(H^5)^2 ≤ H^11 := (mul_le_mul_of_nonneg_right hH (sq_nonneg (H^5))).trans_eq (by ring)
    apply hgr.trans
    apply (Real.rpow_le_rpow (by positivity) hh (by positivity : 0 ≤ γ/22)).trans_eq
    rw [← Real.rpow_natCast_mul hp.le]
    congr 1
    push_cast
    ring
  apply (mul_le_mul h₁ h₂ (Real.exp_pos _).le (by positivity)).trans_eq
  rw [← Real.rpow_add hp,add_halves]


theorem radius_fits (k : ℕ) (hH : lengthConstant k ≤ H)
    (hB : 1 ≤ B) (hB' : B ≤ H^2) (hZ : 1 ≤ Z) (hY : 0 ≤ Y) (hZY : Z*Y ≤ B*B) :
    lengthConstant k * Y ≤ H^5 := by
  have hx := (lengthConstant_ge_one k).trans hH
  have hb := zero_le_one.trans hB
  calc
    _ ≤ H * Y := mul_le_mul_of_nonneg_right hH hY
    _ ≤ H * (B*B) := mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left hY hZ).trans hZY) (zero_le_one.trans hx)
    _ ≤ H * (H^2*H^2) := mul_le_mul_of_nonneg_left (mul_self_le_mul_self hb hB') (zero_le_one.trans hx)
    _ = _ := by ring

theorem absorb_scale {Q : ℝ} (hH : 1 ≤ H) (ha : a ≤ γ/8)
    (hQ : Q ≤ H^(γ/4)) :
    (H^a)^2 * H^(-γ) * Q ≤ H^(-(γ/2)) := by
  have hp := zero_lt_one.trans_le hH
  apply (mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ (H^a)^2 * H^(-γ))).trans
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hH
  push_cast
  linarith

end

end MaynardBigVec

namespace MaynardDegenerate

open Finset Filter Module MaynardArchStep MaynardArchDoubleCount MaynardArchDirection
  MaynardReducedKernel MaynardArchScales MaynardArchRecurrence MaynardArchDyadic
  MaynardManyDirections MaynardLattice MaynardKernelArch MaynardNiceKernel
open scoped Classical Topology

noncomputable section

variable {n k θ : ℕ} {A B R ε γ : ℝ}

def ordered (w : Vec n × Vec n) : Prop := ‖euclidean w.1‖ ≤ ‖euclidean w.2‖

def mass (m : ℕ) (w : Vec n × Vec n) : ℝ :=
  ((‖euclidean w.1‖ * ‖euclidean w.2‖)^m)⁻¹

def referenceMass (hkn : k ≤ n) (θ : ℕ) (R : ℝ) (v : Vec n) : ℝ :=
  ∑ w ∈ fiber hkn θ R R ordered v, mass (n-k) w

theorem mass_nonneg (m : ℕ) (w : Vec n × Vec n) : 0 ≤ mass m w := by
  unfold mass
  positivity

theorem referenceMass_nonneg (hkn : k ≤ n) (θ : ℕ) (R : ℝ) (v : Vec n) :
    0 ≤ referenceMass hkn θ R v := sum_nonneg fun _ _ => mass_nonneg ..

theorem minima_bound (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (v : Vec n)
    {b : Basis (Fin (n-k)) ℤ (tailRows (by omega : k ≤ n) (θ:ℤ) v).mulVecLin.ker}
    (hb : IsReduced b) (hR : lengthConstant k * basisLength b ⟨k,by omega⟩ ≤ R) :
    let Z := basisLength b ⟨0,by omega⟩
    let Y := basisLength b ⟨k,by omega⟩
    Y^k / (∏ j ∈ Iio (⟨k,by omega⟩:Fin (n-k)), basisLength b j) / (Z*Y)^(n-k) ≤
      (lengthConstant k)^(n-k) * referenceMass (by omega : k ≤ n) θ R v := by
  intro Z Y
  let hkn := (by omega : k ≤ n)
  let i : Fin (n-k) := ⟨0,by omega⟩
  let u : Fin (n-k) := ⟨k,by omega⟩
  let x := (b i).val
  let L := lengthConstant k
  have hx : x ≠ 0 := fun he => b.ne_zero i (Subtype.ext he)
  have hz : 0 < Z := basisLength_pos b i
  have hy : 0 < Y := basisLength_pos b u
  have hL : 1 ≤ L := lengthConstant_ge_one k
  have hl := zero_lt_one.trans_le hL
  have hZ : Z ≤ R := (hb.sorted (show i ≤ u from Fin.le_def.mpr (Nat.zero_le _))).trans
    ((le_mul_of_one_le_left hy.le hL).trans hR)
  obtain ⟨j,T,hcard,hT⟩ := many_directions hk (by omega) hθ (by omega : k < n-k) hb
  let f := fun y : Vec n => (x,y)
  have hmap : T.image f ⊆ fiber hkn θ R R ordered v := by
    intro w hw
    obtain ⟨y,hyT,rfl⟩ := mem_image.mp hw
    have ht := hT y hyT
    obtain ⟨hyv,hyR⟩ := mem_points.mp ht.point
    have hmin : Z ≤ ‖euclidean y‖ :=
      hb.shortest i rfl ⟨y,hyv⟩ (fun he => ht.nonzero (congrArg Subtype.val he))
    exact (mem_fiber hkn θ ordered v x y).mpr
      ⟨(mem_eligiblePairs hkn θ ordered x y).mpr
        ⟨hx,hZ,ht.nonzero,hyR.trans hR,(direction_properties ht).1,hmin⟩,(b i).property,hyv⟩
  have hinj : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  apply (div_le_div_of_nonneg_right hcard (pow_nonneg (mul_pos hz hy).le _)).trans
  rw [div_eq_mul_inv,←nsmul_eq_mul,←sum_const,referenceMass,Finset.mul_sum]
  apply sum_le_sum_of_injOn f hinj.injOn hmap
  · intro y hyT
    have ht := hT y hyT
    have hpos : 0 < ‖euclidean y‖ := zero_lt_one.trans_le (euclidean_ge_one ht.nonzero)
    have hupper : ‖euclidean y‖ ≤ L*Y := (mem_points.mp ht.point).2
    change ((Z*Y)^(n-k))⁻¹ ≤ L^(n-k)*((Z*‖euclidean y‖)^(n-k))⁻¹
    rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul,←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_left_comm L]
    exact mul_le_mul_of_nonneg_left hupper hz.le
  · exact fun w _ _ => mul_nonneg (pow_nonneg hl.le _) (mass_nonneg ..)

private theorem square_lengths {Z Y : ℝ} (hn : 3*k < n) (hz : 0 < Z) (hzy : Z ≤ Y) :
    (Z*Y)^(n-k) ≤ (Z^k * Y^(n-2*k))^2 := by
  have hy := hz.trans_le hzy
  rw [mul_pow, mul_pow _ _ 2,←pow_mul,←pow_mul,
    show (n-2*k)*2 = n-k+(n-3*k) by omega,pow_add]
  have h : Z^(n-k) ≤ Z^(k*2)*Y^(n-3*k) := by
    rw [show n-k = k*2+(n-3*k) by omega,pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hzy _) (by positivity)
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ Y^(n-k))).trans_eq (by ring)

private theorem scaled_lengths {Z Y H Q : ℝ} (hn : 3*k < n) (hk : 1 ≤ k)
    (hH : 1 ≤ H) (hB : 1 ≤ B) (hz : 0 < Z) (hzy : Z ≤ Y)
    (hQ : Q^2 ≤ H^ε) (hsize : A^k * H^ε ≤ B^(n-k)) (hA : 1 ≤ A)
    (hbound : Z^k * Y^(n-2*k) ≤ Q * A^k)
    (hγ : 0 < γ) (he : (2*γ)*((n-k:ℕ):ℝ) = ε) :
    Z ≤ B ∧ Z*Y ≤ B*B ∧ Z/B ≤ H^(-γ) ∧ Z*Y/(B*B) ≤ H^(-γ) := by
  have hy := hz.trans_le hzy
  have hA0 := zero_lt_one.trans_le hA
  have hB0 := zero_lt_one.trans_le hB
  have hH0 := zero_lt_one.trans_le hH
  have hw : Z*Y*H^(2*γ) ≤ B*B := by
    apply le_of_pow_le_pow_left₀ (by omega : n-k ≠ 0) (by positivity)
    rw [mul_pow (Z*Y), ←Real.rpow_mul_natCast hH0.le,he]
    have hh := (square_lengths hn hz hzy).trans (pow_le_pow_left₀ (by positivity) hbound 2)
    calc
      _ ≤ (Q*A^k)^2 * H^ε := mul_le_mul_of_nonneg_right hh (by positivity)
      _ ≤ (A^k*H^ε)^2 := by
        rw [mul_pow]
        apply (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hQ (sq_nonneg (A^k))) (by positivity : 0 ≤ H^ε)).trans_eq
        ring
      _ ≤ (B^(n-k))^2 := pow_le_pow_left₀ (by positivity) hsize 2
      _ = _ := by rw [sq,←mul_pow]
  have hu : Z*H^γ ≤ B := by
    apply (sq_le_sq₀ (by positivity) hB0.le).mp
    rw [mul_pow,← Real.rpow_mul_natCast hH0.le,Nat.cast_ofNat,mul_comm γ,sq B]
    exact (mul_le_mul_of_nonneg_right
      (by rw [sq Z]; exact mul_le_mul_of_nonneg_left hzy hz.le : Z^2 ≤ Z*Y)
      (by positivity : 0 ≤ H^(2*γ))).trans hw
  have hlarge := Real.one_le_rpow hH hγ.le
  have hweak := Real.rpow_le_rpow_of_exponent_le hH (show γ ≤ 2*γ by linarith)
  rw [Real.rpow_neg hH0.le]
  refine ⟨(le_mul_of_one_le_right hz.le hlarge).trans hu,
    (le_mul_of_one_le_right (mul_pos hz hy).le (hlarge.trans hweak)).trans hw,?_,?_⟩
  · rw [←one_div,div_le_div_iff₀ hB0 (by positivity),one_mul]
    exact hu
  · rw [←one_div,div_le_div_iff₀ (mul_pos hB0 hB0) (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_left hweak (mul_pos hz hy).le).trans hw

theorem scales (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ H : ℝ in atTop, ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      A^k * H^ε ≤ B^(n-k) → ∀ v ∈ vectors n A,
      ∀ b : Basis (Fin (n-k)) ℤ (tailRows (by omega : k ≤ n) (θ:ℤ) v).mulVecLin.ker,
        IsReduced b → let Z := basisLength b ⟨0,by omega⟩
                      let Y := basisLength b ⟨k,by omega⟩
                      Z ≤ B ∧ Z*Y ≤ B*B ∧ Z/B ≤ H^(-γ) ∧ Z*Y/(B*B) ≤ H^(-γ) := by
  let m := ((n-k:ℕ):ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr (show 0 < n-k by omega)
  let γ := ε / (2*m)
  have hγ : 0 < γ := by unfold γ; positivity
  have he : 2*γ*m = ε := by unfold γ; field_simp
  refine ⟨γ,hγ,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hε).eventually_ge_atTop (latticeConstant n k θ ^ 2)] with H hH hQ
  intro A B hA hB hs v hv b hb Z Y
  obtain ⟨hv0,hvA⟩ := mem_vectors.mp hv
  have hL := zero_le_one.trans (latticeConstant_ge_one (by omega : 0 < n) k θ)
  have hbound := (lengths_product hk hn hθ hv0 hb).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hvA k) hL)
  have hzy : Z ≤ Y := hb.sorted (Fin.le_def.mpr (Nat.zero_le _))
  exact scaled_lengths hn hk hH hB (basisLength_pos b _) hzy hQ hs hA hbound hγ he

def bucket (t : Record n) : ℕ × ℕ :=
  (index ‖euclidean t.2.1‖,index ‖euclidean t.2.2‖)

private def topRadius (j : ℕ) : ℝ := 2*(2:ℝ)^j

private theorem top_fits {x : ℝ} (hx : 1 ≤ x) :
    x ≤ topRadius (index x) ∧ topRadius (index x) ≤ 2*x :=
  ⟨(index_bounds hx).2.le,mul_le_mul_of_nonneg_left (index_bounds hx).1 (by norm_num)⟩

theorem growth_mono {x y G : ℝ} (hG : 0 ≤ G) (hx : 0 < x) (hle : x ≤ y) :
    growth G x ≤ growth G y := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hG
  apply pow_le_pow_left₀ (loglog_nonneg _) _ 2
  exact Real.log_le_log (zero_lt_one.trans_le (le_max_left ..))
    (max_le_max le_rfl (Real.log_le_log hx hle))

private theorem box_weight {x y U V : ℝ} (m : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hu : 1 ≤ U) (hv : 1 ≤ V) (hU : U ≤ 2*x) (hV : V ≤ 2*y) :
    ((x*y)^m)⁻¹ ≤ 4^m/(U*V)^m := by
  have h := mul_le_mul hU hV (zero_le_one.trans hv) (by positivity)
  have hu0 := zero_lt_one.trans_le hu
  have hv0 := zero_lt_one.trans_le hv
  rw [←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (h.trans_eq (by ring)) _

theorem main_sum_fixed (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) :
    let hkn := (by omega : k ≤ n)
    ∃ D G : ℝ, 0 < D ∧ 0 < G ∧ ∀ A U V : ℝ, 1 ≤ A → 1 ≤ U → U ≤ V →
      ((triples hkn θ A U V (fun _ => True)).card:ℝ) ≤
        D*growth G (U*V)*A^(n-2*k)*(U*V)^(n-k) := by
  intro hkn
  obtain ⟨C,G,hC,hG,h⟩ := main_sum hk hn hθ
  let K := scaleUpper k θ
  let r := scaleDelta n k / (k:ℝ)
  have hK : 1 ≤ K := scaleUpper_ge_one k θ
  have hK0 := zero_lt_one.trans_le hK
  refine ⟨C*(K^r+1),G,by positivity,hG,fun A U V hA hU hV => ?_⟩
  have hu := zero_lt_one.trans_le hU
  have hv := hu.trans_le hV
  have hsub : triples hkn θ A U V (fun _ => True) ⊆
      triples hkn θ A U V (smallMinor hkn θ (K*(U*V)^k)) := by
    rintro ⟨v,x,y⟩ hxy
    obtain ⟨hv0,hvA,hx,hxu,hy,hyv,hg,_,hker⟩ := (mem_triples hkn θ _ v x y).mp hxy
    apply (mem_triples hkn θ _ v x y).mpr
    refine ⟨hv0,hvA,hx,hxu,hy,hyv,hg,?_,hker⟩
    intro j
    apply (determinant_bound hkn θ x y hxu hyv j).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (lengthConstant_ge_one k))
  have hs : saving k (scaleDelta n k) K U V ≤ K^r+1 := by
    exact add_le_add le_rfl (min_le_left ..)
  apply ((Nat.cast_le.mpr (card_le_card hsub)).trans (h A U V K hA hU hV hK0.le)).trans
  have hg := zero_le_one.trans (growth_ge_one hG.le (U*V))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs hC.le) hg)
      (by positivity : 0 ≤ A^(n-2*k)*(U*V)^(n-k))).trans_eq (by ring)

private theorem reference_eq (hkn : k ≤ n) (θ : ℕ) (A R : ℝ) :
    (∑ v ∈ vectors n A, referenceMass hkn θ R v) =
      ∑ t ∈ triples hkn θ A R R ordered, mass (n-k) t.2 := by
  simp only [referenceMass,fiber,triples,sum_filter,sum_product]

private theorem bucket_card {hkn : k ≤ n} (A R : ℝ) (θ : ℕ) :
    ((triples hkn θ A R R ordered).image bucket).card ≤ (index R+1)^2 := by
  let I := range (index R+1)
  have hs : (triples hkn θ A R R ordered).image bucket ⊆ I ×ˢ I := by
    intro j hj
    obtain ⟨⟨v,x,y⟩,hxy,rfl⟩ := mem_image.mp hj
    obtain ⟨_,_,_,hx,_,hy,_⟩ := (mem_triples hkn θ _ v x y).mp hxy
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (index_mono hx)),
      mem_range.mpr (Nat.lt_succ_of_le (index_mono hy))⟩
  exact (card_le_card hs).trans_eq (by rw [card_product,←sq];simp only [I,card_range])

private theorem bucket_mass {hkn : k ≤ n} {D G : ℝ} (hD : 0 < D) (hG : 0 < G)
    (hmain : ∀ A U V : ℝ, 1 ≤ A → 1 ≤ U → U ≤ V →
      ((triples hkn θ A U V (fun _ => True)).card:ℝ) ≤
        D*growth G (U*V)*A^(n-2*k)*(U*V)^(n-k))
    (hA : 1 ≤ A) {q : ℕ × ℕ} (hq : q ∈ (triples hkn θ A R R ordered).image bucket) :
    (∑ t ∈ triples hkn θ A R R ordered with bucket t = q, mass (n-k) t.2) ≤
      4^(n-k) * D * growth G (4*R^2) * A^(n-2*k) := by
  let S := (triples hkn θ A R R ordered).filter (fun t => bucket t = q)
  let U := topRadius q.1
  let V := topRadius q.2
  have dims {v x y : Vec n} (ht : (v,x,y) ∈ S) :
      1 ≤ U ∧ U ≤ V ∧ ‖euclidean x‖ ≤ U ∧ ‖euclidean y‖ ≤ V ∧
        U ≤ 2*‖euclidean x‖ ∧ V ≤ 2*‖euclidean y‖ ∧ U*V ≤ 4*R^2 := by
    obtain ⟨ht,heq⟩ := mem_filter.mp ht
    obtain ⟨_,_,hx0,hx,hy0,hy,_,hord,_⟩ := (mem_triples hkn θ ordered v x y).mp ht
    have h₁ := euclidean_ge_one hx0
    have h₂ := euclidean_ge_one hy0
    have hxy : ‖euclidean x‖ ≤ ‖euclidean y‖ := hord
    have hu : ‖euclidean x‖ ≤ U ∧ U ≤ 2*‖euclidean x‖ := by
      unfold U
      rw [←heq]
      exact top_fits h₁
    have hv : ‖euclidean y‖ ≤ V ∧ V ≤ 2*‖euclidean y‖ := by
      unfold V
      rw [←heq]
      exact top_fits h₂
    have hle : U ≤ V := by
      unfold U V
      rw [←heq]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (index_mono hxy)) (by norm_num)
    refine ⟨h₁.trans hu.1,hle,hu.1,hv.1,hu.2,hv.2,?_⟩
    have hR := (norm_nonneg _).trans hx
    exact (mul_le_mul (hu.2.trans (by gcongr : 2*‖euclidean x‖ ≤ 2*R))
      (hv.2.trans (by gcongr : 2*‖euclidean y‖ ≤ 2*R))
      ((norm_nonneg _).trans hv.1) (by positivity)).trans_eq (by ring)
  obtain ⟨⟨v,x,y⟩,ht,he⟩ := mem_image.mp hq
  obtain ⟨hu,huv,_,_,_,_,hr⟩ := dims (show (v,x,y) ∈ S from mem_filter.mpr ⟨ht,he⟩)
  have hv := hu.trans huv
  have hp := zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hu hv)
  have hs : S ⊆ triples hkn θ A U V (fun _ => True) := by
    rintro ⟨v,x,y⟩ h
    obtain ⟨hv0,hvA,hx0,_,hy0,_,hg,_,hker⟩ :=
      (mem_triples hkn θ ordered v x y).mp (mem_filter.mp h).1
    exact (mem_triples ..).mpr ⟨hv0,hvA,hx0,(dims h).2.2.1,hy0,(dims h).2.2.2.1,hg,trivial,hker⟩
  have hc := (Nat.cast_le.mpr (card_le_card hs)).trans (hmain A U V hA hu huv)
  have hrow (t : Record n) (h : t ∈ S) : mass (n-k) t.2 ≤ 4^(n-k)/(U*V)^(n-k) := by
    obtain ⟨v,x,y⟩ := t
    obtain ⟨_,_,_,_,hx,hy,_⟩ := dims h
    obtain ⟨_,_,hx0,_,hy0,_⟩ := (mem_triples hkn θ ordered v x y).mp (mem_filter.mp h).1
    exact box_weight _ (zero_lt_one.trans_le (euclidean_ge_one hx0))
      (zero_lt_one.trans_le (euclidean_ge_one hy0)) hu hv hx hy
  have hsum := sum_le_card_nsmul S _ _ hrow
  rw [nsmul_eq_mul] at hsum
  have hA' := zero_lt_one.trans_le hA
  calc
    _ ≤ (D*growth G (U*V)*A^(n-2*k)*(U*V)^(n-k)) * (4^(n-k)/(U*V)^(n-k)) :=
      hsum.trans (mul_le_mul_of_nonneg_right hc (by positivity))
    _ = 4^(n-k)*D*growth G (U*V)*A^(n-2*k) := by
      rw [mul_assoc,mul_div_cancel₀ _ (pow_pos hp _).ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (growth_mono hG.le hp hr) (by positivity)) (by positivity)

theorem reference_bound (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) :
    let hkn := (by omega : k ≤ n)
    ∃ D G : ℝ, 0 < D ∧ 0 < G ∧ ∀ A R : ℝ, 1 ≤ A → 1 ≤ R →
      (∑ v ∈ vectors n A, referenceMass hkn θ R v) ≤
        D*(1+Real.log R)^2*growth G (4*R^2)*A^(n-2*k) := by
  intro hkn
  obtain ⟨D,G,hD,hG,hmain⟩ := main_sum_fixed hk hn hθ
  obtain ⟨L,hL,hcount⟩ := single_count 1 (le_refl (1:ℝ))
  refine ⟨4^(n-k)*D*L^2,G,by positivity,hG,fun A R hA hR => ?_⟩
  let T := triples hkn θ A R R ordered
  have hmap : ∀ t ∈ T, bucket t ∈ T.image bucket := fun _ ht => mem_image_of_mem _ ht
  have hl : ((index R+1:ℕ):ℝ) ≤ L*(1+Real.log R) := by
    simpa only [index,pow_one,one_mul] using hcount R hR
  have hnum : ((T.image bucket).card:ℝ) ≤ (L*(1+Real.log R))^2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hl 2)
    exact_mod_cast bucket_card (hkn:=hkn) A R θ
  rw [reference_eq,←sum_fiberwise_of_maps_to hmap]
  have hh := sum_le_card_nsmul (T.image bucket)
    (fun q => ∑ t ∈ T with bucket t = q, mass (n-k) t.2) _
    (fun _ hq => bucket_mass hD hG hmain hA hq)
  rw [nsmul_eq_mul] at hh
  have hpos := zero_lt_one.trans_le hA
  have hg := growth_ge_one hG.le (4*R^2)
  exact hh.trans ((mul_le_mul_of_nonneg_right hnum (by positivity)).trans_eq (by ring))

end
end MaynardDegenerate

namespace MaynardBigVec

open Finset Module Filter MaynardReducedKernel MaynardReducedBasis MaynardLattice MaynardKernelArch
open MaynardArchDoubleCount MaynardArchStep MaynardArchRecurrence MaynardManyDirections MaynardDegenerate
open scoped Classical

noncomputable section

variable {n k θ : ℕ} {A B H ε a γ : ℝ}

def factor (n k : ℕ) : ℝ := pairConstant (n-k) * (lengthConstant k)^(n-k)

theorem factor_pos (n k : ℕ) : 0 < factor n k :=
  mul_pos (pairConstant_pos _) (pow_pos (zero_lt_one.trans_le (lengthConstant_ge_one _)) _)

theorem big_fiber (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (hH : lengthConstant k ≤ H)
    (hB : 1 ≤ B) (hB' : B ≤ H^2) (ha : 0 < a) (v : Vec n)
    {b : Basis (Fin (n-k)) ℤ (tailRows (by omega : k ≤ n) (θ:ℤ) v).mulVecLin.ker}
    (hb : IsReduced b)
    (hZY : basisLength b ⟨0,by omega⟩ * basisLength b ⟨k,by omega⟩ ≤ B*B)
    (hscale : basisLength b ⟨0,by omega⟩ * basisLength b ⟨k,by omega⟩ / (B*B) ≤ H^(-γ)) :
    (if short (by omega : k ≤ n) θ H B a v then (0:ℝ)
      else ((points (tailRows (by omega : k ≤ n) (θ:ℤ) v) B).card:ℝ)^2) ≤
    factor n k * (H^a)^2 * H^(-γ) * (B*B)^(n-k) *
      referenceMass (by omega : k ≤ n) θ (H^5) v := by
  let hkn := (by omega : k ≤ n)
  let i : Fin (n-k) := ⟨0,by omega⟩
  let u : Fin (n-k) := ⟨k,by omega⟩
  let Z := basisLength b i
  let Y := basisLength b u
  have hZ := basisLength_ge_one b i
  have hY := basisLength_pos b u
  have hz : 0 < Z := zero_lt_one.trans_le hZ
  have hy : 0 < Y := hY
  have hH' := (lengthConstant_ge_one k).trans hH
  have hH0 := zero_lt_one.trans_le hH'
  have hB0 := zero_lt_one.trans_le hB
  have hp := factor_pos n k
  have hm := referenceMass_nonneg hkn θ (H^5) v
  split
  · positivity
  next h =>
    have hbig : ∃ j, B ≤ basisLength b j * H^a := by
      by_contra! hs
      exact h ⟨b,hb,fun j => (hs j).le⟩
    have hr := radius_fits k hH hB hB' hZ hY.le hZY
    have hmin := minima_bound hk hn hθ v hb hr
    have hcnt := pair_count hb i u rfl hB0 (Real.one_le_rpow hH' ha.le) hZY hbig
    have hpair := pairConstant_pos (n-k)
    have hl := zero_lt_one.trans_le (lengthConstant_ge_one k)
    apply hcnt.trans
    apply (mul_le_mul_of_nonneg_left hmin
      (show 0 ≤ pairConstant (n-k) * (H^a)^2 * (Z*Y/(B*B)) * (B*B)^(n-k) by positivity)).trans
    calc
      _ ≤ pairConstant (n-k) * (H^a)^2 * H^(-γ) * (B*B)^(n-k) *
          ((lengthConstant k)^(n-k) * referenceMass hkn θ (H^5) v) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hscale (by positivity)) (by positivity)) (by positivity)
      _ = _ := by unfold factor; ring


theorem big_vec_of_mass (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (hε : 0 < ε)
    {D G : ℝ} (hD : 0 < D) (hG : 0 < G)
    (href : ∀ A R : ℝ, 1 ≤ A → 1 ≤ R →
      (∑ v ∈ vectors n A, referenceMass (by omega : k ≤ n) θ R v) ≤
        D * (1+Real.log R)^2 * growth G (4*R^2) * A^(n-2*k)) :
    ∃ a₀ δ : ℝ, 0 < a₀ ∧ 0 < δ ∧ ∀ᶠ H : ℝ in atTop, ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∀ A B : ℝ, 1 ≤ A → 1 ≤ B → B ≤ H^2 → A^k * H^ε ≤ B^(n-k) →
      (∑ v ∈ vectors n A, if short (by omega : k ≤ n) θ H B a v then (0:ℝ)
        else ((points (tailRows (by omega : k ≤ n) (θ:ℤ) v) B).card:ℝ)^2) ≤
      H^(-δ) * A^(n-2*k) * (B*B)^(n-k) := by
  let hkn := (by omega : k ≤ n)
  obtain ⟨γ,hγ,hscale⟩ := scales hk hn hθ hε
  have hp := factor_pos n k
  have hh := reference_absorb hG (mul_pos hp hD) (show 0 < γ/4 by positivity)
  refine ⟨γ/8,γ/2,by positivity,by positivity,?_⟩
  filter_upwards [hscale,hh,eventually_ge_atTop (lengthConstant k)] with H hsc habs hH
  intro a ha ha₀ A B hA hB hB' hs
  have hH' := (lengthConstant_ge_one k).trans hH
  have hH0 := zero_lt_one.trans_le hH'
  have hA0 := zero_lt_one.trans_le hA
  have hB0 := zero_lt_one.trans_le hB
  have hmass := href A (H^5) hA (one_le_pow₀ hH')
  let F := factor n k * (H^a)^2 * H^(-γ) * (B*B)^(n-k)
  have hF : 0 ≤ F := by unfold F; positivity
  calc
    _ ≤ ∑ v ∈ vectors n A, F * referenceMass hkn θ (H^5) v := by
      apply sum_le_sum
      intro v hv
      obtain ⟨b,hb⟩ := exists_tail_basis hkn (by omega) hθ (mem_vectors.mp hv).1
      obtain ⟨_,hZY,_,hsmall⟩ := hsc A B hA hB hs v hv b hb
      exact big_fiber hk hn hθ hH hB hB' ha v hb hZY hsmall
    _ ≤ F * (D * (1+Real.log (H^5))^2 * growth G (4*(H^5)^2) * A^(n-2*k)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hmass hF
    _ = (H^a)^2 * H^(-γ) *
        (factor n k * D * (1+Real.log (H^5))^2 * growth G (4*(H^5)^2)) *
        A^(n-2*k) * (B*B)^(n-k) := by unfold F; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (absorb_scale hH' ha₀ habs) (by positivity)) (by positivity)


theorem big_vec_uniform (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (hε : 0 < ε) :
    ∃ a₀ δ : ℝ, 0 < a₀ ∧ 0 < δ ∧ ∀ᶠ H : ℝ in atTop, ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∀ A B : ℝ, 1 ≤ A → 1 ≤ B → B ≤ H^2 → A^k * H^ε ≤ B^(n-k) →
      (∑ v ∈ vectors n A, if short (by omega : k ≤ n) θ H B a v then (0:ℝ)
        else ((points (tailRows (by omega : k ≤ n) (θ:ℤ) v) B).card:ℝ)^2) ≤
      H^(-δ) * A^(n-2*k) * (B*B)^(n-k) := by
  obtain ⟨D,G,hD,hG,h⟩ := reference_bound hk hn hθ
  exact big_vec_of_mass hk hn hθ hε hD hG h

theorem big_vec (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (hε : 0 < ε) :
    ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧ ∀ᶠ H : ℝ in atTop,
      ∀ A B : ℝ, 1 ≤ A → 1 ≤ B → B ≤ H^2 → A^k * H^ε ≤ B^(n-k) →
      (∑ v ∈ vectors n A, if short (by omega : k ≤ n) θ H B a v then (0:ℝ)
        else ((points (tailRows (by omega : k ≤ n) (θ:ℤ) v) B).card:ℝ)^2) ≤
      H^(-δ) * A^(n-2*k) * (B*B)^(n-k) := by
  obtain ⟨a,δ,ha,hδ,h⟩ := big_vec_uniform hk hn hθ hε
  refine ⟨a,δ,ha,hδ,?_⟩
  filter_upwards [h] with H hH
  exact hH a ha le_rfl

end

end MaynardBigVec

namespace MaynardBigVec

open Filter

theorem column_scales {n k : ℕ} {L D ε : ℝ} (hn : 0 < n) (hkn : k ≤ n)
    (hL : 1 ≤ L) (hD : 1 ≤ D) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ A : ℝ, 1 ≤ A → (H:ℝ)^(((k:ℝ)+ε)/n) ≤ (H:ℝ)/A →
      1 ≤ L*A ∧ 1 ≤ D*H/A ∧ D*H/A ≤ (H:ℝ)^2 ∧
      (L*A)^k*(H:ℝ)^(ε/2) ≤ (D*H/A)^(n-k) ∧ A ≤ (H:ℝ) := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hp := (tendsto_rpow_atTop (half_pos hε)).comp ht
  filter_upwards [ht.eventually_ge_atTop D,hp.eventually_ge_atTop (L^k)] with H hDH hLH
  intro A hA hsize
  have hH := hD.trans hDH
  have hH0 := zero_lt_one.trans_le hH
  have hA0 := zero_lt_one.trans_le hA
  have hD0 := zero_lt_one.trans_le hD
  have hB := (Real.one_le_rpow hH (show 0 ≤ ((k:ℝ)+ε)/n by positivity)).trans hsize
  have hB0 := zero_lt_one.trans_le hB
  have hd : (H:ℝ)/A ≤ D*H/A := by
    rw [mul_div_assoc]
    exact le_mul_of_one_le_left hB0.le hD
  refine ⟨one_le_mul_of_one_le_of_one_le hL hA,hB.trans hd,?_,?_,(one_le_div hA0).mp hB⟩
  · rw [sq]
    exact (div_le_self (by positivity : 0 ≤ D*H) hA).trans (mul_le_mul_of_nonneg_right hDH hH0.le)
  apply le_trans _ (pow_le_pow_left₀ hB0.le hd _)
  apply le_of_mul_le_mul_right _ (pow_pos hB0 k)
  have hpow : (H:ℝ)^((k:ℝ)+ε) ≤ ((H:ℝ)/A)^n := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hsize n)
    rw [← Real.rpow_mul_natCast hH0.le,div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  calc
    _ = L^k * (H:ℝ)^(ε/2) * (H:ℝ)^k := by rw [mul_pow,div_pow]; field_simp
    _ ≤ (H:ℝ)^(ε/2) * (H:ℝ)^(ε/2) * (H:ℝ)^k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLH (by positivity)) (by positivity)
    _ = (H:ℝ)^((k:ℝ)+ε) := by
      rw [← Real.rpow_add hH0,add_halves,Real.rpow_add hH0,Real.rpow_natCast,mul_comm]
    _ ≤ ((H:ℝ)/A)^n := hpow
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel hkn]

end MaynardBigVec
