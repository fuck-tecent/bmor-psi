import Conjectures.Goldbach.Hx1454MeanSquare.Part022
import Conjectures.Goldbach.Hx1454MeanSquare.Part023
import Conjectures.Goldbach.Hx1454MeanSquare.Part024
import Conjectures.Goldbach.Hx1454MeanSquare.Part025
import Conjectures.Goldbach.Hx1454MeanSquare.Part026

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.ExcessSlice -/
section
namespace HXMS19.Boxes

open ExtendedModel ArcChoice AddCircle Finset EndpointPowers

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P T D : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
private theorem excess_constant {τ : ℝ} (ht : 2^640 ≤ τ) :
    2^629*4^4*(4*τ)^2 ≤ τ^4 := by
  have h : (2:ℝ)^641 ≤ τ^2 := by
    calc
      _ ≤ 2^(640*2) := pow_le_pow_right₀ (by norm_num) (by decide)
      _ ≤ τ^2 := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) ht _
  apply le_trans _ (show (2:ℝ)^641*τ^2 ≤ τ^4 from
    (mul_le_mul_of_nonneg_right h (sq_nonneg τ)).trans_eq (by ring))
  rw [mul_pow,← mul_assoc]
  apply le_of_eq
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_mul,← pow_add,← pow_add]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
noncomputable def normalized (X : ℕ) (δ V : ℝ) := V^2 / (4*(X:ℝ)^(δ/4))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem normalize_excess (hd : 0 < δ) (h : SliceBudget X δ T D)
    (he : (X:ℝ)*(X:ℝ)^(19/8+δ) < (J.card:ℝ)*V^4) :
    2^629*(Real.sqrt (4*(X:ℝ)))^(27/4:ℝ) < (J.card:ℝ)*(normalized X δ V)^2 := by
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr h.pos
  have hs : (Real.sqrt (4*(X:ℝ)))^(27/4:ℝ) ≤ 4^4*(X:ℝ)^(27/8:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),
      show (1/2:ℝ)*(27/4) = 27/8 by norm_num,Real.mul_rpow (by norm_num) hx.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [normalized,div_pow,← mul_div_assoc,lt_div_iff₀ (by positivity),← pow_mul]
  apply lt_of_le_of_lt _ he
  calc
    _ ≤ 2^629*(4^4*(X:ℝ)^(27/8:ℝ))*(4*(X:ℝ)^(δ/4))^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
    _ = 2^629*4^4*(4*(X:ℝ)^(δ/4))^2*(X:ℝ)^(27/8:ℝ) := by ac_rfl
    _ ≤ ((X:ℝ)^(δ/4))^4*(X:ℝ)^(27/8:ℝ) :=
      mul_le_mul_of_nonneg_right (excess_constant (h.room hd).2.1) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx,
        mul_comm (X:ℝ),← Real.rpow_add_one hx.ne']
      congr 1
      push_cast
      ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem slice_scales (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hd : 0 < δ) (h : SliceBudget X δ T D) (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (he : (X:ℝ)*(X:ℝ)^(19/8+δ) < (J.card:ℝ)*V^4) :
    2*(X:ℝ)^(3/8:ℝ) < (2:ℝ)^c.2 * width s l ∧
    ∃ p : Params, FiniteScales p (Real.sqrt (4*(X:ℝ))) ((2^c.2:ℕ):ℝ) J.card
      (normalized X δ V) P ∧ p.σ = 0 := by
  obtain ⟨r⟩ := screen_slice hψ hm h.pos hb h.log h.divisors
  obtain ⟨hprime,hheight⟩ := slice_height hd h hb he r
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast h.pos
  have hx' := zero_lt_one.trans_le hx
  have hp := hb.five.narrow.flat.product
  have hn : 0 < (J.card:ℝ) := lt_trans (by positivity) hp.critical.2.1
  have hv := hp.block.2.1
  have hQ : 1 < Real.sqrt (4*(X:ℝ)) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hM : (length s:ℝ) ≤ 4*(X:ℝ) := by exact_mod_cast hp.upper.le
  obtain ⟨hP,hN⟩ := hp.critical.height_count h.pos hp.block
  refine ⟨hprime,finite_scales (D := (width s l:ℝ)) hQ hn (by unfold normalized; positivity)
    (by positivity) (by exact_mod_cast hb.upper.trans hb.ordered) ?_ ?_ ?_ hP
    (normalize_excess hd h he)⟩
  · rw [Real.sq_sqrt (by positivity)]
    exact le_trans (by exact_mod_cast (Nat.mul_le_mul_right _ hb.upper).trans hb.product) hM
  · rw [normalized,Real.sq_sqrt (by positivity),Nat.cast_pow,Nat.cast_ofNat,
      div_lt_iff₀ (by positivity)]
    apply hheight.trans_le
    have hW : 0 ≤ (2:ℝ)^c.2 * width s l := by positivity
    have hl : (length s:ℝ) ≤ 4*(4*(X:ℝ)) := by linarith only [hM,hx]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ (X:ℝ)^(δ/4))) hW).trans_eq (by ring)
  · rw [normalized,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact hN.trans_eq (by ring)

end HXMS19.Boxes
end

/- Goldbach19.SampleTable -/
section
namespace HXMS19.Sample

open AddCircle Finset Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def band (S : ℕ) : Finset ℕ := (Ico S (2*S)).filter Nat.Prime

def table (J : Finset ℕ) (S : ℕ) : Finset (ℕ × ℕ) := J ×ˢ band S

theorem card_band_le (S : ℕ) : (band S).card ≤ S := by
  apply (card_filter_le _ _).trans
  rw [Nat.card_Ico]
  omega

noncomputable def cell (K : ℕ) (x : AddCircle (1:ℝ)) : ℕ :=
  ⌊(K:ℝ) * (equivIco 1 0 x).val⌋₊

noncomputable def center (K y : ℕ) : AddCircle (1:ℝ) :=
  ((((y:ℝ) + 1/2) / K : ℝ) : AddCircle (1:ℝ))

variable {K : ℕ}

theorem cell_bounds (K : ℕ) (x : AddCircle (1:ℝ)) :
    (cell K x : ℝ) ≤ (K:ℝ) * (equivIco 1 0 x).val ∧
      (K:ℝ) * (equivIco 1 0 x).val < cell K x + (1:ℝ) :=
  ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (equivIco 1 0 x).property.1),
    Nat.lt_floor_add_one _⟩

theorem cell_lt (hK : 0 < K) (x : AddCircle (1:ℝ)) : cell K x < K := by
  have hu : (equivIco 1 0 x).val < 1 := by simpa using (equivIco 1 0 x).property.2
  exact Nat.cast_lt (α:=ℝ) |>.mp ((cell_bounds K x).1.trans_lt
    (mul_lt_of_lt_one_right (by positivity) hu))

private theorem norm_lift_le (z : ℝ) : ‖(z : AddCircle (1:ℝ))‖ ≤ |z| := by
  rcases le_total |z| (|(1:ℝ)|/2) with h | h
  · exact ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr h).le
  · exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans h

theorem cell_close (hK : 0 < K) {x y : AddCircle (1:ℝ)} (h : cell K x = cell K y) :
    ‖x-y‖ < 1/(K:ℝ) := by
  have hx := cell_bounds K x
  rw [h] at hx
  have hy := cell_bounds K y
  have hp : 0 < (K:ℝ) := by positivity
  have hu := norm_lift_le ((equivIco 1 0 x).val - (equivIco 1 0 y).val)
  rw [AddCircle.coe_sub, AddCircle.coe_equivIco, AddCircle.coe_equivIco] at hu
  apply hu.trans_lt
  rw [lt_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, abs_lt]
  constructor <;> linarith

theorem center_close (hK : 0 < K) (x : AddCircle (1:ℝ)) :
    ‖x - center K (cell K x)‖ ≤ 1/(2*(K:ℝ)) := by
  have hx := cell_bounds K x
  have hp : 0 < (K:ℝ) := by positivity
  have hu := norm_lift_le ((equivIco 1 0 x).val - ((cell K x:ℝ) + 1/2)/K)
  rw [AddCircle.coe_sub, AddCircle.coe_equivIco] at hu
  apply hu.trans
  rw [abs_le]
  constructor <;> field_simp <;> linarith

noncomputable def bin (X K : ℕ) (t : AddCircle (1:ℝ)) (w : ℕ × ℕ) : ℕ :=
  cell K (orbitLabel X t w)

noncomputable def n (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (y : ℕ) : ℝ :=
  ((I.filter fun w => g w = y).card:ℝ)

noncomputable def np (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (y p : ℕ) : ℝ :=
  ((I.filter fun w => g w = y ∧ w.2 = p).card:ℝ)

noncomputable def energy (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (K : ℕ) : ℝ :=
  ∑ y ∈ range K, (n I g y)^2

noncomputable def tagEnergy (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (K S : ℕ) : ℝ :=
  ∑ y ∈ range K, ∑ p ∈ band S, (np I g y p)^2

end HXMS19.Sample
end

/- Goldbach19.SamplePrime -/
section
namespace HXMS19.Sample

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Boxes PrimeCut

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j k K A : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ}

theorem prime_flag (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (h : 2*(X:ℝ)^(3/8:ℝ) < (2:ℝ)^c.2 * width s l) : c.1 = true := by
  obtain ⟨z,hz⟩ := hb.support
  have he := (hb.prime h z hz).1
  rw [← (mem_filter.mp hz).2]
  simp [sliceKey,he]

theorem prime_rect (hk : 1 < K) (ha : K^2 < A) (hc : c.1 = true) (w : ℕ → ℂ) :
    (∑ z ∈ slice K (atomBand A) c, w (shortPart z * longPart z)) =
      ∑ u ∈ Ico 1 K, ∑ p ∈ band (2^c.2), if p*u ∈ atomBand A then w (p*u) else 0 := by
  have hlast (z : Tag) (hz : z ∈ slice K (atomBand A) c) : z.2.2 = 1 := by
    rw [← (mem_filter.mp hz).2] at hc
    simpa [sliceKey] using hc
  have high (a : ℕ) (h : a ∈ atomBand A) : K^2 < a := ha.trans_le (mem_Ico.mp h).1
  calc
    _ = ∑ b ∈ Ico 1 K ×ˢ band (2^c.2) with b.2*b.1 ∈ atomBand A, w (b.2*b.1) := by
      refine sum_bij (fun z _ => (z.1,z.2.1)) ?_ ?_ ?_ ?_
      · intro z hz
        obtain ⟨ho,hs,_,_,hl,hu⟩ := member_window hk ha hz
        have he := hlast z hz
        rw [he] at hs
        obtain ⟨hprod,hj,hjk,hp⟩ := (stop_last hk (high _ ho)).mp hs
        simp only [shortPart,he,ite_true] at hl hu
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨hj,hjk⟩,
          mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,hu⟩,hp⟩⟩,?_⟩
        change z.2.1 * z.1 ∈ atomBand A
        rwa [mul_comm,hprod]
      · intro z hz u hu he
        exact Prod.ext (Prod.ext_iff.mp he).1 (Prod.ext (Prod.ext_iff.mp he).2
          ((hlast z hz).trans (hlast u hu).symm))
      · rintro ⟨u,p⟩ h
        obtain ⟨hup,hm⟩ := mem_filter.mp h
        obtain ⟨hu,hp⟩ := mem_product.mp hup
        obtain ⟨hj,hjk⟩ := mem_Ico.mp hu
        obtain ⟨hpu,hprime⟩ := mem_filter.mp hp
        obtain ⟨hl,hr⟩ := mem_Ico.mp hpu
        have hlog : Nat.log 2 p = c.2 := Nat.log_eq_of_pow_le_of_lt_pow hl
          (by rw [pow_succ,mul_comm]; exact hr)
        have he : original (u,p,1) = p*u := by simp [original,mul_comm]
        refine ⟨(u,p,1),mem_filter.mpr ⟨(mem_records hk high _).mpr ?_,?_⟩,rfl⟩
        · rw [he]
          exact ⟨hm,(stop_last hk (high _ hm)).mpr ⟨mul_comm u p,hj,hjk,hprime⟩⟩
        · exact Prod.ext (by simp [sliceKey,hc]) (by simp [sliceKey,shortPart,hlog])
      · intro z hz
        simp [shortPart,longPart,hlast z hz]
    _ = _ := by rw [sum_filter,sum_product]

def freq (b : ℕ × ℕ) : ℕ := b.1 * b.2

def longTable (X K S M : ℕ) : Finset (ℕ × ℕ) :=
  (Ico 1 K ×ˢ Icc 1 (4*X)).filter fun b => freq b * S ≤ min (4*X) (2^81*M)

private theorem drop_outside (hψ : Cutoff ψ) (hx : 0 < X)
    (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (b : ℕ × ℕ) (hout : ¬ freq b * 2^c.2 ≤ min (4*X) (2^81*length s))
    (p : ℕ) (hp : p ∈ band (2^c.2)) (hw : p*b.1 ∈ atomBand (width s i)) :
    (rest s i b.2:ℂ) * ((atom (4*X) j i (p*b.1):ℂ) *
      testWeight ψ X t J (p*b.1*b.2)) = 0 := by
  by_cases h : rest s i b.2 = 0
  · simp [h]
  have hs : b.2 * width s i ≤ 2^80 * length s :=
    rest_support s i hb.five.narrow.flat.product.order h
  have hh : freq b * 2^c.2 ≤ p*b.1*b.2 := by
    unfold freq
    rw [mul_comm (b.1*b.2), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (mem_Ico.mp (mem_filter.mp hp).1).1)
  have hM : p*b.1*b.2 ≤ 2^81 * length s := by
    calc
      _ ≤ 2*width s i*b.2 := Nat.mul_le_mul_right _ (mem_Ico.mp hw).2.le
      _ = 2*(b.2*width s i) := by ring
      _ ≤ 2*(2^80*length s) := Nat.mul_le_mul_left _ hs
      _ = _ := by ring
  have hY : 4*X < p*b.1*b.2 := lt_of_not_ge fun hu => hout (hh.trans (le_min hu hM))
  have hy : 4*(X:ℝ) ≤ (p*b.1*b.2:ℕ) := by exact_mod_cast hY.le
  rw [testWeight,weights,ite_eq_right (show p*b.1*b.2 ≠ 0 by omega),
    hψ.zero _ ((one_le_div (by positivity : 0 < 4*(X:ℝ))).mpr hy)]
  simp only [Complex.ofReal_zero,zero_mul,mul_zero]

theorem prime_pairing_rect (hψ : Cutoff ψ) (hx : 0 < X)
    (hb : SliceBlock ψ X δ t J V P j s i l k c) (hc : c.1 = true) :
    slicePairing ψ X t J s i (2^k) c =
      ∑ b ∈ longTable X (2^k) (2^c.2) (length s), ∑ p ∈ band (2^c.2),
        if p*b.1 ∈ atomBand (width s i) then
          (rest s i b.2:ℂ) * ((atom (4*X) j i (p*b.1):ℂ) *
            testWeight ψ X t J (p*b.1*b.2)) else 0 := by
  rw [slicePairing,prime_rect hb.start hb.below hc]
  let R := Ico 1 (2^k) ×ˢ Icc 1 (4*X)
  let f (b : ℕ × ℕ) (p : ℕ) := if p*b.1 ∈ atomBand (width s i) then
    (rest s i b.2:ℂ) * ((atom (4*X) j i (p*b.1):ℂ) * testWeight ψ X t J (p*b.1*b.2)) else 0
  calc
    _ = ∑ b ∈ R, ∑ p ∈ band (2^c.2), f b p := by
      rw [sum_product]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm (s:=Icc 1 (4*X))]
      refine sum_congr rfl fun p _ => ?_
      by_cases h : p*u ∈ atomBand (width s i) <;> simp [f,h,atomContribution]
    _ = _ := by
      symm
      apply sum_subset (filter_subset _ _)
      intro b hb' hmiss
      have hnot : ¬ freq b * 2^c.2 ≤ min (4*X) (2^81*length s) :=
        fun h => hmiss (mem_filter.mpr ⟨hb',h⟩)
      refine sum_eq_zero fun p hp => ?_
      split
      next hw => exact drop_outside hψ hx hb b hnot p hp hw
      · rfl

end HXMS19.Sample
end

/- Goldbach19.SamplePairing -/
section
namespace HXMS19.Sample

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Boxes Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ}

theorem band_bounds (hb : SliceBlock ψ X δ t J V P j s i l k c)
    {p : ℕ} (hp : p ∈ band (2^c.2)) : 0 < p ∧ p ≤ 4*X := by
  obtain ⟨hp,hprime⟩ := mem_filter.mp hp
  exact ⟨hprime.pos,(mem_Ico.mp hp).2.le.trans ((Nat.mul_le_mul_left _ hb.upper).trans hb.inside)⟩

theorem long_bounds (_hb : SliceBlock ψ X δ t J V P j s i l k c)
    {m : ℕ × ℕ} (hu : m ∈ longTable X (2^k) (2^c.2) (length s)) :
    m.1 ∈ Icc 1 (4*X) ∧ m.2 ∈ Icc 1 (4*X) ∧ freq m ∈ Icc 1 (4*X) ∧
      freq m * 2^c.2 ≤ 2^81*length s := by
  obtain ⟨hmem,hf⟩ := mem_filter.mp hu
  obtain ⟨hm,hn⟩ := mem_product.mp hmem
  have h1 := (mem_Ico.mp hm).1
  have h2 := (mem_Icc.mp hn).1
  have hle := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2:ℕ)^c.2)).trans
    (hf.trans (min_le_left _ _))
  exact ⟨mem_Icc.mpr ⟨h1,(Nat.le_mul_of_pos_right _ h2).trans hle⟩,hn,
    mem_Icc.mpr ⟨Nat.mul_pos h1 h2,hle⟩,hf.trans (min_le_right _ _)⟩

noncomputable def shortCoeff (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ))
    (a : ℕ → ℂ) (w : ℕ × ℕ) : ℂ := phaseAt ψ X t w.1 * a w.2

noncomputable def longCoeff (s : Shape (4*X) j) (i : Part j) (b : ℕ → ℂ) (m : ℕ × ℕ) : ℂ :=
  b m.1 * (rest s i m.2:ℂ)

noncomputable def primeTest (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ)
    (s : Shape (4*X) j) (i : Part j) (k S : ℕ) (a b : ℕ → ℂ) : ℂ :=
  screenedSum (table J S) (longTable X (2^k) S (length s)) X t id freq
    (shortCoeff ψ X t a) (longCoeff s i b) (windowKeys (4*X) (width s i) Prod.snd Prod.fst)
    Prod.snd (fun m => smooth ψ X (freq m))

theorem test_eq (hb : SliceBlock ψ X δ t J V P j s i l k c) (a b : ℕ → ℂ) :
    primeTest ψ X t J s i k (2^c.2) a b =
      ∑ m ∈ longTable X (2^k) (2^c.2) (length s), ∑ p ∈ band (2^c.2),
        if p*m.1 ∈ atomBand (width s i) then
          (rest s i m.2:ℂ) * ((a p * b m.1) * testWeight ψ X t J (p*m.1*m.2)) else 0 := by
  unfold primeTest screenedSum table
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hu,_,hf,_⟩ := long_bounds hb hm
  rw [sum_product_right,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hp0,hpY⟩ := band_bounds hb hp
  have hpos : 0 < p*freq m := Nat.mul_pos hp0 (mem_Icc.mp hf).1
  rw [mul_sum]
  have hwin (r : ℕ) := screened_window (x:=@Prod.snd ℕ ℕ) (y:=@Prod.fst ℕ ℕ)
    (s:=(r,p)) (m:=m) (f:=labelledPhase (fun w => orbitLabel X t (id w))
      (shortCoeff ψ X t a) freq) (width_pos s i) (Y:=4*X) hpY (mem_Icc.mp hu).1
  unfold atomBand
  by_cases h : p*m.1 ∈ Ico (width s i) (2*width s i)
  · rw [ite_eq_left h,show p*m.1*m.2 = p*freq m by rw [freq,mul_assoc],
      testWeight,weights,ite_eq_right hpos.ne',Nat.cast_mul,mul_sum,mul_sum,mul_sum]
    refine sum_congr rfl fun r _ => ?_
    have he : fourier ((p*freq m:ℕ):ℤ) (t + sample X r) =
        fourier (freq m:ℤ) (p • (t + sample X r)) := by
      rw [fourier_apply,fourier_apply,Nat.mul_comm p,natCast_zsmul,natCast_zsmul,mul_smul]
    rw [he,hwin r,ite_eq_left h]
    simp only [longCoeff,shortCoeff,phaseAt,labelledPhase,orbitLabel,id_eq,smooth]
    ring
  · rw [ite_eq_right h]
    refine sum_eq_zero fun r _ => ?_
    rw [hwin r,ite_eq_right h,mul_zero,mul_zero]

theorem prime_split (hψ : Cutoff ψ) (hx : 0 < X)
    (hb : SliceBlock ψ X δ t J V P j s i l k c) (hc : c.1 = true)
    (a b : Bool → ℕ → ℂ)
    (hab : ∀ x y : ℕ, 0 < x → 0 < y → (atom (4*X) j i (x*y):ℂ) =
      a false x * b false y + a true x * b true y) :
    slicePairing ψ X t J s i (2^k) c = primeTest ψ X t J s i k (2^c.2) (a false) (b false)
      + primeTest ψ X t J s i k (2^c.2) (a true) (b true) := by
  rw [prime_pairing_rect hψ hx hb hc,test_eq hb,test_eq hb,← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [hab p m.1 (band_bounds hb hp).1 (mem_Icc.mp (long_bounds hb hm).1).1]
  split <;> ring

private theorem flat_at_four (hb : SliceBlock ψ X δ t J V P j s i l k c) :
    1 ≤ ‖(atom (4*X) j l 4:ℂ)‖ := by
  obtain ⟨a,rfl⟩ := hb.five.flat l hb.right
  rcases a with a | ⟨⟩
  · rw [atom,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne (by decide),
      Nat.cast_one,Complex.ofReal_one,norm_one]
  rw [atom,ArithmeticFunction.log_apply,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  rw [show ((4:ℕ):ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9]

set_option maxRecDepth 4096 in

theorem choose_test (hψ : Cutoff ψ) (hx : 0 < X)
    (hb : SliceBlock ψ X δ t J V P j s i l k c) (hc : c.1 = true) :
    ∃ a b : ℕ → ℂ,
      (∀ x ∈ Icc 1 (4*X), ‖a x‖ ≤ 1 + Real.log (4*(X:ℝ))) ∧
      (∀ y ∈ Icc 1 (4*X), ‖b y‖ ≤ 1 + Real.log (4*(X:ℝ))) ∧
      (J.card:ℝ)*V ≤ 4*(depth (4*X):ℝ)*loss (4*X)*‖primeTest ψ X t J s i k (2^c.2) a b‖ := by
  obtain ⟨a,b,hab,ha,hu⟩ := screen_weights hx hb
  let f (e : Bool) := primeTest ψ X t J s i k (2^c.2) (a e) (b e)
  obtain ⟨e,he⟩ : ∃ e, ‖f false‖ + ‖f true‖ ≤ 2*‖f e‖ := by
    rcases le_total ‖f false‖ ‖f true‖ with h | h
    · exact ⟨true, by linarith⟩
    · exact ⟨false, by linarith⟩
  refine ⟨a e,b e,?_,fun y hy => hu e y (mem_Icc.mp hy).1 (mem_Icc.mp hy).2,?_⟩
  · intro x hx'
    obtain ⟨h1,h2⟩ := mem_Icc.mp hx'
    have h := ha e x 4 h1 h2 (by decide) (by omega)
    rw [norm_mul] at h
    exact (le_mul_of_one_le_right (norm_nonneg _) (flat_at_four hb)).trans h
  · have h := hb.large
    rw [prime_split hψ hx hb hc a b hab] at h
    have hl := loss_pos (4*X)
    apply h.trans
    exact (mul_le_mul_of_nonneg_left ((norm_add_le (f false) (f true)).trans he)
      (by positivity : 0 ≤ 2*(depth (4*X):ℝ)*loss (4*X))).trans_eq
      (show 2*(depth (4*X):ℝ)*loss (4*X)*(2*‖f e‖) = 4*(depth (4*X):ℝ)*loss (4*X)*‖f e‖ by ring)

end HXMS19.Sample
end

/- Goldbach19.SampleClose -/
section
namespace HXMS19.Sample

open Collision Finset AddCircle

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {K : ℕ} {B : ℝ}

private def moveCell (K : ℕ) (d : ℤ) (i : ℕ) : ℕ :=
  (((i:ℤ) + d) % K).toNat

private theorem close_offset (hK : 0 < K) (hr : (K:ℝ) * (1/(8*B)) ≤ 129)
    {x y : AddCircle (1:ℝ)} (h : ‖x - y‖ ≤ 1/(8*B)) :
    ∃ d ∈ Icc (-129:ℤ) 129, cell K y = moveCell K d (cell K x) := by
  let a := (equivIco 1 0 x).val
  let b := (equivIco 1 0 y).val
  let z := round (a - b)
  have hu : |a - b - (z:ℝ)| ≤ 1/(8*B) := by
    have he := UnitAddCircle.norm_eq (x := a - b)
    rw [AddCircle.coe_sub, AddCircle.coe_equivIco, AddCircle.coe_equivIco] at he
    exact he.ge.trans h
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp hu).1 (Nat.cast_nonneg (α:=ℝ) K)
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp hu).2 (Nat.cast_nonneg (α:=ℝ) K)
  let d := (cell K y:ℤ) - cell K x + z * K
  have hd : -(130:ℝ) < (d:ℝ) ∧ (d:ℝ) < 130 := by
    dsimp only [d]
    push_cast
    dsimp only [a, b] at hl hh
    constructor <;> linarith only [hl, hh, hr, cell_bounds K x, cell_bounds K y]
  have hd' : -(130:ℤ) < d ∧ d < 130 := by exact_mod_cast hd
  refine ⟨d, mem_Icc.mpr (by omega), ?_⟩
  unfold moveCell
  rw [show (cell K x:ℤ) + d = cell K y + z * (K:ℤ) by unfold d; ring,
    Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _)
      (by exact_mod_cast cell_lt hK y), Int.toNat_natCast]

private theorem sum_moveCell (hK : 0 < K) (d : ℤ) (f : ℕ → ℝ) :
    (∑ i ∈ range K, f (moveCell K d i)) = ∑ i ∈ range K, f i := by
  have hp : (0:ℤ) < K := by exact_mod_cast hK
  have hm (a : ℤ) (i : ℕ) (_ : i ∈ range K) : moveCell K a i ∈ range K :=
    mem_range.mpr ((Int.toNat_lt' hK).mpr (Int.emod_lt_of_pos _ hp))
  have hi (a : ℤ) (i : ℕ) (h : i ∈ range K) : moveCell K (-a) (moveCell K a i) = i := by
    unfold moveCell
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne'), Int.emod_add_emod, add_neg_cancel_right, Int.emod_eq_of_lt (Int.natCast_nonneg _)
        (by exact_mod_cast mem_range.mp h), Int.toNat_natCast]
  exact sum_nbij' (moveCell K d) (moveCell K (-d)) (hm d) (hm (-d))
    (hi d) (by simpa only [neg_neg] using hi (-d)) (fun _ _ => rfl)

private theorem offset_count (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (hK : 0 < K)
    (hg : ∀ w ∈ I, g w ∈ range K) (d : ℤ) :
    (∑ w ∈ I, n I g (moveCell K d (g w))) ≤ energy I g K := by
  calc
    _ = ∑ i ∈ range K, n I g i * n I g (moveCell K d i) := by
      rw [sum_by_label I (range K) g hg]
      refine sum_congr rfl fun i _ => ?_
      unfold n
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]
    _ ≤ ∑ i ∈ range K, ((n I g i)^2 + (n I g (moveCell K d i))^2) / 2 := by
      refine sum_le_sum fun i _ => ?_
      nlinarith only [sq_nonneg (n I g i - n I g (moveCell K d i))]
    _ = _ := by
      rw [← sum_div, sum_add_distrib, sum_moveCell hK d (fun i => (n I g i)^2), energy]
      ring

theorem close_pairs_bins (I : Finset (ℕ × ℕ)) (x : ℕ × ℕ → AddCircle (1:ℝ))
    (hB : 1 ≤ B) (hK : K = ⌈1024 * B⌉₊) :
    closePairs I x B ≤ 1024 * energy I (fun w => cell K (x w)) K := by
  have hb : 0 < B := zero_lt_one.trans_le hB
  have hk : 0 < K := by rw [hK, Nat.ceil_pos]; positivity
  have hr : (K:ℝ) * (1/(8*B)) ≤ 129 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), hK]
    linarith only [hB, Nat.ceil_lt_add_one (show 0 ≤ 1024 * B by positivity)]
  let g (w : ℕ × ℕ) := cell K (x w)
  let D := Icc (-129:ℤ) 129
  have hg (w : ℕ × ℕ) (_ : w ∈ I) : g w ∈ range K := mem_range.mpr (cell_lt hk _)
  calc
    _ ≤ ∑ w ∈ I, ∑ d ∈ D, n I g (moveCell K d (g w)) := by
      unfold closePairs
      refine sum_le_sum fun w _ => ?_
      have hs : (I.filter fun v => ‖x w - x v‖ ≤ 1/(8*B)) ⊆
          D.biUnion (fun d => I.filter fun v => g v = moveCell K d (g w)) := by
        intro v hv
        obtain ⟨hv, hc⟩ := mem_filter.mp hv
        obtain ⟨d, hd, he⟩ := close_offset hk hr hc
        exact mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨hv, he⟩⟩
      unfold n
      exact_mod_cast (card_le_card hs).trans card_biUnion_le
    _ = ∑ d ∈ D, ∑ w ∈ I, n I g (moveCell K d (g w)) := sum_comm
    _ ≤ ∑ _d ∈ D, energy I g K := sum_le_sum fun d _ => offset_count I g hk hg d
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
      norm_num [D, Int.card_Icc]

end HXMS19.Sample
end
