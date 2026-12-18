import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part028
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part024
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part025

-- WindowGates
section
open Finset Filter NumberField CMGold
open scoped Classical BigOperators ComplexConjugate unitInterval
namespace Seven
noncomputable section
namespace Window
open Aux WedgeGrid ConeSelection

variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
    {Δ : AddSubgroup O} {B b θ : ℝ} {D m N k T n : ℕ}
    {γ C₀ : ℝ} {z : O}

lemma rise_ramp (t : ℝ) {w : ℝ} (hw : 0 < w) (x : ℝ) :
    Ramp t w x (rise t w x) := by
  refine ⟨(clip_bounds _).1,(clip_bounds _).2,?_,?_⟩
  · intro hx
    rw [rise,edgeClip,max_eq_left (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hx) hw.le),min_eq_right zero_le_one]
  intro hx
  rw [rise,edgeClip,min_eq_left]
  exact le_max_of_le_right ((le_div_iff₀ hw).mpr (by linarith))

abbrev Features := Option (Fin 6 × Fin 6 × Bool)

def readArray (x : Features → I) : SixArray :=
  fun i j => decode fun β => x (some (i,j,β))

lemma read_cost_lip (x y : Features → I) {d : ℝ} (hd : 0 ≤ d)
    (hh : ∀ i, |(x i:ℝ)-y i| ≤ d) :
    |cost6 (readArray x) - cost6 (readArray y)| ≤ 20*d := by
  rw [show 20*d = 5*(4*d) by ring]
  exact cost6_lipschitz _ _ (by positivity)
    (fun i j _ => decode_lip _ _ (fun β => hh (some (i,j,β))))

def hinge (D : ℕ) (u : ℝ) (i : ℕ) :=
  rise ((i+1:ℝ)*(D:ℝ)⁻¹) (D:ℝ)⁻¹ u

def slot (x : Features → I) (i : Fin D) :=
  gateLevel D i * (hinge D (cost6 (readArray x)) i.val -
    hinge D (cost6 (readArray x)) (i.val+1))

lemma hinge_abs (u v : ℝ) (j : ℕ) : |hinge D u j - hinge D v (j+1)| ≤ 1 := by
  have h₀ := clip_bounds (((u-((j+1:ℝ)*(D:ℝ)⁻¹))/(D:ℝ)⁻¹))
  have h₁ := clip_bounds (((v-(((j+1:ℕ)+1:ℝ)*(D:ℝ)⁻¹))/(D:ℝ)⁻¹))
  rw [abs_le,hinge,hinge,rise,rise]
  constructor <;> linarith

lemma slot_abs (x : Features → I) (i : Fin D) : |slot x i| ≤ 1 := by
  rw [slot,abs_mul,abs_of_pos (gateLevel_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (gateLevel_le _)).trans (hinge_abs _ _ _)

lemma slot_lip (x y : Features → I) {d : ℝ} (hd : 0 ≤ d)
    (hh : ∀ i, |(x i:ℝ)-y i| ≤ d) (i : Fin D) :
    |slot x i-slot y i| ≤ 40*D*d := by
  have hD : 0 < (D:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hj (j : ℕ) :
      |hinge D (cost6 (readArray x)) j - hinge D (cost6 (readArray y)) j| ≤ 20*d*D := by
    refine (rise_lip _ (inv_pos.mpr hD) _ _).trans ?_
    rw [div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_right (read_cost_lip _ _ hd hh) hD.le
  rw [slot,slot,← mul_sub,abs_mul,abs_of_pos (gateLevel_pos _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (gateLevel_le _)).trans ?_
  have h₁ := abs_le.mp (hj i.val)
  have h₂ := abs_le.mp (hj (i.val+1))
  rw [abs_le]
  constructor <;> linarith

def pairSlot (i j : Fin D) (a : ℝ) (x : Features → I) := slot x i + a*slot x j

def coeff (b : ℝ) (i j : Fin D) (a : ℝ) (x : Features → I) :=
  ratio b (x none) * pairSlot i j a x

def gateLip (D : ℕ) (b : ℝ) := (1/b)*(80*D) + (2/b^2)*2

lemma pair_abs (i j : Fin D) {a : ℝ} (ha : |a| ≤ 1) (x : Features → I) :
    |pairSlot i j a x| ≤ 2 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith [slot_abs x i,(mul_le_of_le_one_left (abs_nonneg _) ha).trans (slot_abs x j)]

lemma coeff_abs (hb : 0 < b) (i j : Fin D) {a : ℝ} (ha : |a| ≤ 1) (x : Features → I) :
    |coeff b i j a x| ≤ (1/b)*2 := by
  rw [coeff,abs_mul]
  exact mul_le_mul (ratio_range hb _) (pair_abs _ _ ha _) (abs_nonneg _) (by positivity)

lemma coeff_lip (hb : 0 < b) (i j : Fin D) {a : ℝ} (ha : |a| ≤ 1)
    (x y : Features → I) (d : ℝ) (hd : 0 ≤ d) (hh : ∀ i, |(x i:ℝ)-y i| ≤ d) :
    |coeff b i j a x - coeff b i j a y| ≤ gateLip D b * d := by
  have ht : |pairSlot i j a x - pairSlot i j a y| ≤ 80*D*d := by
    rw [pairSlot,pairSlot,add_sub_add_comm,← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith [slot_lip x y hd hh i,slot_lip x y hd hh j,
      mul_le_of_le_one_left (abs_nonneg (slot x j-slot y j)) ha]
  have hc := (ratio_lip hb (x none) (y none)).trans
    (mul_le_mul_of_nonneg_left (hh none) (by positivity))
  refine (lip_product (ratio_range hb _) (pair_abs _ _ ha _) ht hc).trans_eq ?_
  rw [gateLip]
  ring

local instance : Nonempty Direction := ⟨⟨(0,1),by decide⟩⟩

def powerMean (A : SixArray) := 𝔼 e : Direction, ‖A e.val.1 e.val.2‖^2

lemma powerMean_range (A : SixArray) (hA : ∀ i j, ‖A i j‖ ≤ 1) :
    powerMean A ∈ Set.Icc (0:ℝ) 1 :=
  ⟨expect_nonneg fun _ _ => sq_nonneg _,
   expect_le univ_nonempty fun _ _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (hA _ _) 2).trans_eq (one_pow _)⟩

def threshold (θ : ℝ) := (θ/60)^2

lemma powerMean_high (A : SixArray) (hθ : 0 < θ) (ha : θ < cost6 A) :
    rise (threshold θ) (threshold θ) (powerMean A) = 1 := by
  have ht : 0 < threshold θ := by unfold threshold; positivity
  apply (rise_ramp _ ht _).high
  have hh : ∃ i j, i ≠ j ∧ θ/5 < ‖A i j‖ := by
    by_contra! h
    linarith [cost6_le_five A (by positivity : 0 ≤ θ/5) h]
  obtain ⟨i,j,hij,hij'⟩ := hh
  have hd := single_le_sum (f := fun e : Direction => ‖A e.val.1 e.val.2‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ (⟨(i,j),hij⟩:Direction))
  rw [powerMean,Fintype.expect_eq_sum_div_card]
  apply (le_div_iff₀ (by positivity)).mpr
  refine le_trans ?_ hd
  exact (mul_le_mul_of_nonneg_left direction_card (by positivity)).trans
    (by unfold threshold; dsimp; nlinarith)

lemma powerMean_edge (A : SixArray) (hθ : 0 < θ)
    (ha : rise (threshold θ) (threshold θ) (powerMean A) ≠ 0) :
    ∃ i j, i ≠ j ∧ 2*(θ/120) ≤ ‖A i j‖ := by
  have ht : 0 < threshold θ := by unfold threshold; positivity
  by_contra! h
  apply ha
  apply (rise_ramp _ ht _).low
  unfold threshold powerMean
  refine expect_le univ_nonempty fun e _ =>
    pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  linarith [h _ _ e.property]

def gates (D : ℕ) (θ : ℝ) (A L : SixArray) : Fin D → ℝ :=
  gateWeight D (rise (threshold θ) (threshold θ) (powerMean A)) (hinge D (cost6 L))

def features (A L : SixArray) (hA : ∀ i j, ‖A i j‖ ≤ 1) (hL : ∀ i j, ‖L i j‖ ≤ 1) :
    Features → I
  | none => ⟨powerMean A,powerMean_range A hA⟩
  | some (i,j,β) => encode (L i j) (hL i j) β

lemma read_features (A L : SixArray) (hA : ∀ i j, ‖A i j‖ ≤ 1) (hL : ∀ i j, ‖L i j‖ ≤ 1) :
    readArray (features A L hA hL) = L := by
  funext i j
  exact decode_encode (L i j) (hL i j)

lemma coeff_gates (A L : SixArray) (hA : ∀ i j, ‖A i j‖ ≤ 1) (hL : ∀ i j, ‖L i j‖ ≤ 1)
    (hθ : 0 < θ) (i j : Fin D) (a : ℝ) :
    coeff (threshold θ) i j a (features A L hA hL) * powerMean A =
      gateLevel D i * gates D θ A L i + a * (gateLevel D j * gates D θ A L j) := by
  have ht : 0 < threshold θ := by unfold threshold; positivity
  rw [coeff,mul_right_comm,features,ratio_identity ht]
  simp only [pairSlot,slot,read_features,gates,gateWeight]
  ring

lemma power_band {A : AddChar G ℂ → SixArray} (hB : 0 ≤ B)
    (h : ∀ i j, i ≠ j → Band φ Δ B 1 (fun χ => A χ i j)) :
    Band φ Δ (B+B) 1 (fun χ => (powerMean (A χ):ℂ)) := by
  let u (e : Direction) (χ : AddChar G ℂ) := ((‖A χ e.val.1 e.val.2‖^2:ℝ):ℂ)
  have hh (e : Direction) (_ : e ∈ univ) : Band φ Δ (B+B) 1 (u e) := by
    have hh := h _ _ e.property
    simpa only [u,Complex.mul_conj,Complex.normSq_eq_norm_sq,mul_one] using hh.mul hh.conjBand
  have he := Band.avg univ univ_nonempty (add_nonneg hB hB) hh
  simpa only [powerMean,u,expect_eq_sum_div_card,Complex.ofReal_div,
    Complex.ofReal_sum,Complex.ofReal_natCast] using he

lemma feature_bands {A L : AddChar G ℂ → SixArray}
    (hA : ∀ χ i j, ‖A χ i j‖ ≤ 1) (hL : ∀ χ i j, ‖L χ i j‖ ≤ 1)
    (hB : 0 ≤ B) (ha : ∀ i j, i ≠ j → Band φ Δ B 1 (fun χ => A χ i j))
    (hl : ∀ i j, Band φ Δ B 1 (fun χ => L χ i j)) (d : Features) :
    Band φ Δ (B+B) 1 (fun χ =>
      ((features (A χ) (L χ) (hA χ) (hL χ) d:ℝ):ℂ)) := by
  rcases d with _|⟨i,j,β⟩
  · exact power_band hB ha
  exact (band_encode hB (fun χ => hL χ i j) (hl i j) β).mono
    (le_add_of_nonneg_right hB) le_rfl

variable [NeZero k] [NeZero N]

def localArray (W : WedgeGrid m k N γ C₀) (φ : O →+ G) (z : O) (g : ℤ × ℤ)
    (χ : AddChar G ℂ) : SixArray := fun i j =>
  𝔼 l, wedgeLayer φ z (unitScale m g : O) (positions realPeriod)
    (wedgeUnits m W.h) χ l i j

lemma local_unit (W : WedgeGrid m k N γ C₀) (φ : O →+ G) (z : O) (g : ℤ × ℤ)
    (χ : AddChar G ℂ) (i j : Fin 6) : ‖localArray W φ z g χ i j‖ ≤ 1 := by
  refine (RCLike.norm_expect_le (K:=ℂ)).trans
    (expect_le univ_nonempty fun l _ => (RCLike.norm_expect_le (K:=ℂ)).trans ?_)
  exact expect_le univ_nonempty fun x _ => (χ.norm_apply _).le

lemma base_unit (φ : O →+ G) (m T : ℕ) (z : O) (χ : AddChar G ℂ) (i j : Fin 6) :
    ‖edgeSymbol φ z (positions realPeriod) (unitPool m T) χ i j‖ ≤ 1 := by
  have hu : (unitPool m T).Nonempty := (unit_nonempty m T).elim fun i =>
    ⟨_,mem_image_of_mem _ i.property⟩
  exact (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le hu fun u _ => (χ.norm_apply _).le)

def packet (W : WedgeGrid m k N γ C₀) (φ : O →+ G) (z : O) (T D : ℕ) (θ : ℝ)
    (g : ℤ × ℤ) (χ : AddChar G ℂ) :=
  gates D θ (edgeSymbol φ z (positions realPeriod) (unitPool m T) χ)
    (localArray W φ z g χ)

lemma packet_system [NeZero D] [Fintype (Γ n)]
    (W : WedgeGrid m k N γ C₀) (φ : O →+ Γ n) (z : O) (T : ℕ) (hθ : 0 < θ) :
    GateSystem W φ z T θ (packet W φ z T D θ) := by
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  have aux (g : ℤ × ℤ) (χ : AddChar (Γ n) ℂ) :=
    gate_pack (D:=D) (W.localCost_bounds φ z g χ).2
      (q := rise (threshold θ) (threshold θ)
        (powerMean (edgeSymbol φ z (positions realPeriod) (unitPool m T) χ)))
      (clip_bounds _).1 (clip_bounds _).2 (h := hinge D (W.localCost φ z g χ))
      (fun _ => rise_ramp _ (inv_pos.mpr hd) _)
  exact ⟨fun g _ χ => (aux g χ).1,fun g _ χ => (aux g χ).2.1,
    fun g _ χ => (aux g χ).2.2.1,fun g _ χ h =>
      (aux g χ).2.2.2 (powerMean_high _ hθ h)⟩

def paired (f g : G → ℂ) (a : ℝ) : G → ℂ := fun x => f x + (a:ℂ) * g x

lemma paired_transform (f g : G → ℂ) (a : ℝ) (χ : AddChar G ℂ) :
    fiberFourier (paired f g a) χ = fiberFourier f χ + (a:ℂ)*fiberFourier g χ := by
  simp only [paired,fiberFourier,add_mul,sum_add_distrib,mul_assoc,mul_sum]

omit [NeZero N] in
lemma packet_edges [Fintype (Γ n)] (W : WedgeGrid m k N γ C₀) (z : O) (T : ℕ)
    (hθ : 0 < θ) (g : ℤ × ℤ) (P : Γ n → ℝ) (i j : Fin D) (a : ℝ) :
    let F := layerTest P (gateLevel D) (packet W (gridMap n) z T D θ g)
    OnEdges n m T z (θ/120) (paired (F i) (F j) a) := by
  intro F χ hχ
  apply powerMean_edge _ hθ
  intro h
  simp only [F,paired_transform,layerTest_fourier,packet,gates,gateWeight,h,zero_mul,
    mul_zero,Complex.ofReal_zero,add_zero] at hχ
  exact hχ rfl

def diagWave (φ : O →+ G) (m T : ℕ) (z : O) (P : G → ℝ) : G → ℂ :=
  wedgeInv fun χ =>
    (powerMean (edgeSymbol φ z (positions realPeriod) (unitPool m T) χ):ℂ) *
      realTransform P χ

def moments (W : WedgeGrid m k N γ C₀) (φ : O →+ G) (z : O) (T : ℕ)
    (g : ℤ × ℤ) (χ : AddChar G ℂ) : Features → I :=
  features _ _ (base_unit φ m T z χ) (local_unit W φ z g χ)

lemma packet_wave (W : WedgeGrid m k N γ C₀) (φ : O →+ G) (z : O) (T : ℕ)
    (hθ : 0 < θ) (g : ℤ × ℤ) (P : G → ℝ) (i j : Fin D) (a : ℝ) (χ : AddChar G ℂ) :
    let F := layerTest P (gateLevel D) (packet W φ z T D θ g)
    fiberFourier (paired (F i) (F j) a) χ =
      (coeff (threshold θ) i j a (moments W φ z T g χ):ℂ) *
        fiberFourier (diagWave φ m T z P) χ := by
  intro F
  rw [paired_transform,diagWave,wedge_fourier_inv,← mul_assoc,← Complex.ofReal_mul,
    moments,coeff_gates _ _ _ _ hθ]
  simp only [F,layerTest_fourier,packet,Complex.ofReal_add,Complex.ofReal_mul]
  ring

end Window
end
end Seven
end

-- WindowEnergy
section
open Finset Filter NumberField CMGold
open scoped Classical BigOperators ComplexConjugate
namespace Seven
noncomputable section
namespace Window
open Aux WedgeGrid ConeSelection

variable {G : Type} [AddCommGroup G] [Fintype G] {U : Finset O}
    {h M m T n : ℕ} {ε δ c C t : ℝ} {z : O} {S : Finset ℕ}

local instance : Nonempty Direction := ⟨⟨(0,1),by decide⟩⟩

lemma norm_pow_avg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℂ) (k : ℕ) :
    ‖𝔼 i ∈ s, f i‖^k ≤ 𝔼 i ∈ s, ‖f i‖^k := by
  obtain ⟨i,hi⟩ := hs
  let : Nonempty (↑s) := ⟨⟨i,hi⟩⟩
  have hh := norm_pow_expect (fun i : s => f i.val) k
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card]
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,Fintype.card_coe] at hh
  rw [← sum_finset_coe f,← sum_finset_coe (fun i => ‖f i‖^k)]
  exact hh

def translate (φ : O →+ G) (z : O) (e : Direction) (u : O) :=
  φ (displacement z (positions realPeriod) e.val.1 e.val.2 u)

lemma mean_pair (a : O → G) (χ : AddChar G ℂ) (U : Finset O) :
    ((‖𝔼 u ∈ U, χ (a u)‖^2:ℝ):ℂ) =
      𝔼 u ∈ U, 𝔼 v ∈ U, χ (a u - a v) := by
  have h : conj (𝔼 u ∈ U, χ (a u)) = 𝔼 v ∈ U, conj (χ (a v)) := by
    rw [expect_eq_sum_div_card,expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,h,expect_mul]
  refine expect_congr rfl fun u _ => ?_
  rw [mul_expect]
  exact expect_congr rfl fun v _ => by
    rw [AddChar.map_sub_eq_div,div_eq_mul_inv,AddChar.inv_apply_eq_conj]

theorem diagWave_eval (φ : O →+ G) (m T : ℕ) (z : O) (P : G → ℝ) (x : G) :
    diagWave φ m T z P x = 𝔼 e : Direction, 𝔼 u ∈ unitPool m T,
      (((𝔼 v ∈ unitPool m T, P (x-translate φ z e u+translate φ z e v)):ℝ):ℂ) := by
  have h (χ : AddChar G ℂ) :
      (powerMean (edgeSymbol φ z (positions realPeriod) (unitPool m T) χ):ℂ) =
        𝔼 e : Direction, 𝔼 u ∈ unitPool m T, 𝔼 v ∈ unitPool m T,
          χ (translate φ z e u - translate φ z e v) := by
    rw [powerMean,Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
      Complex.ofReal_natCast,← Fintype.expect_eq_sum_div_card]
    exact expect_congr rfl fun e _ => mean_pair (translate φ z e) χ _
  simp only [diagWave,wedgeInv,h,expect_mul]
  rw [expect_comm]
  refine expect_congr rfl fun e _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun u _ => ?_
  rw [expect_comm,expect_eq_sum_div_card (s:=unitPool m T),
    expect_eq_sum_div_card (s:=unitPool m T),Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast]
  refine congrArg (· / _) (sum_congr rfl fun v _ => ?_)
  have hw := wedge_inv_fourier (fun y => (P y:ℂ)) (x-translate φ z e u+translate φ z e v)
  refine Eq.trans ?_ hw
  unfold wedgeInv realTransform
  refine expect_congr rfl fun χ _ => ?_
  rw [show -(x-translate φ z e u+translate φ z e v) =
    (translate φ z e u-translate φ z e v) + -x by abel,AddChar.map_add_eq_mul]
  ring

theorem diagWave_fourth (φ : O →+ G) (m T : ℕ) (z : O) (P : G → ℝ) {D : ℝ}
    (h : ∀ i j, i ≠ j → (∑ x, (𝔼 v ∈ unitPool m T,
      P (x+φ (displacement z (positions realPeriod) i j v)))^4) ≤ D) :
    (∑ x, ‖diagWave φ m T z P x‖^4) ≤ D := by
  have hu : (unitPool m T).Nonempty := (unit_nonempty m T).elim fun i =>
    ⟨_,mem_image_of_mem _ i.property⟩
  let a (e : Direction) (x : G) := 𝔼 v ∈ unitPool m T, P (x + translate φ z e v)
  have he (x : G) : ‖diagWave φ m T z P x‖^4 ≤
      𝔼 e : Direction, 𝔼 u ∈ unitPool m T, (a e (x-translate φ z e u))^4 := by
    rw [diagWave_eval]
    refine (norm_pow_expect _ _).trans (expect_le_expect fun e _ =>
      (norm_pow_avg _ hu _ _).trans ?_)
    exact expect_le_expect fun u _ => by
      rw [Complex.norm_real,Real.norm_eq_abs,(show Even 4 by exact ⟨2,rfl⟩).pow_abs]
  refine (sum_le_sum (s:=univ) fun x _ => he x).trans ?_
  rw [← expect_sum_comm]
  refine expect_le univ_nonempty fun e _ => ?_
  rw [← expect_sum_comm]
  refine expect_le hu fun u _ => ?_
  exact le_trans (le_of_eq (Equiv.sum_comp (Equiv.subRight (translate φ z e u))
    (fun x => (a e x)^4))) (h _ _ e.property)

theorem diagWave_support (q : ConeSelection m z ε δ c C T h S)
    (n : ℕ) [Fintype (Γ n)] (j : Fin 6) (x : Γ n) (hx : x ∉ q.Δ n) :
    diagWave (gridMap n) m T z (q.F n j) x = 0 := by
  rw [diagWave_eval]
  refine expect_eq_zero fun e _ => expect_eq_zero fun u hu => ?_
  apply Complex.ofReal_eq_zero.mpr
  refine expect_eq_zero fun v hv => q.F_support n j _ ?_
  intro hs
  have h₁ := q.displacement_mem n e.val.1 e.val.2 u hu
  have h₂ := q.displacement_mem n e.val.1 e.val.2 v hv
  unfold translate at hs
  exact hx (by simpa using (q.Δ n).add_mem ((q.Δ n).sub_mem hs h₂) h₁)

lemma supported_second (s : AddSubgroup G) (F : G → ℂ) (hf : ∀ x ∉ s, F x = 0) :
    (∑ x, ‖F x‖^2)^2 ≤ (Fintype.card s:ℝ) * ∑ x, ‖F x‖^4 := by
  let w (x : G) := if x ∈ s then (1:ℝ) else 0
  have hw : ∑ x, w x = (Fintype.card s:ℝ) := by
    rw [Fintype.card_subtype]
    simp [w]
  rw [← hw]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun x _ => by unfold w; split <;> norm_num)
    (fun _ _ => by positivity) ?_
  intro x _
  by_cases h : x ∈ s
  · simp [w,h,← pow_mul]
  simp [hf x h]

lemma diagWave_two (q : ConeSelection m z ε δ c C T h S)
    (n : ℕ) [Fintype (Γ n)] (j : Fin 6) {D : ℝ} (hD : 0 ≤ D) (hp : 0 < q.density)
    (hs : (29/5:ℝ) * q.density * Fintype.card (q.Δ n) ≤ totalMass (q.F n))
    (hf : (∑ x, ‖diagWave (gridMap n) m T z (q.F n j) x‖^4) ≤
      D * totalMass (q.F n) * q.density^3) :
    (∑ x, ‖diagWave (gridMap n) m T z (q.F n j) x‖^2) ≤
      (1+D) * totalMass (q.F n) * q.density := by
  have hm : 0 ≤ totalMass (q.F n) := le_trans (by positivity) hs
  have hh : (Fintype.card (q.Δ n):ℝ) * q.density ≤ totalMass (q.F n) := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (q.Δ n))]
  refine le_of_sq_le_sq ?_ (by positivity)
  refine (supported_second _ _ (diagWave_support q n j)).trans
    ((mul_le_mul_of_nonneg_left hf (by positivity)).trans ?_)
  calc
    _ = (Fintype.card (q.Δ n):ℝ) * q.density * (D * totalMass (q.F n)*q.density^2) := by ring
    _ ≤ totalMass (q.F n) * (D * totalMass (q.F n)*q.density^2) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = D * (totalMass (q.F n)*q.density)^2 := by ring
    _ ≤ (1+D)^2 * (totalMass (q.F n)*q.density)^2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by ring

theorem diagWave_bounds (hz : z ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ Y : ℕ in atTop, ∀ {ε δ c C : ℝ}, 0 < ε → ε ≤ 1/1000 →
      0 < δ → 0 < c → ∀ᶠ t : ℝ in atTop,
      ∀ (q : FiberShell (freezeStep Y) z ε δ c C t) (g : UnitGridChoice q)
        [Fintype (Γ g.n)] (j : Fin 6),
      let f := diagWave (gridMap g.n) (freezeStep Y) (scaleT t) z (q.F g.n j)
      (∑ x, ‖f x‖^2) ≤ R * totalMass (q.F g.n) * q.density ∧
      (∑ x, ‖f x‖^4) ≤ R * totalMass (q.F g.n) * q.density^3 := by
  obtain ⟨D,hD,hh⟩ := Fourth.shifted_fourth hz
  refine ⟨1+D,by positivity,?_⟩
  filter_upwards [hh] with Y hY ε δ c C he he' hδ hc
  filter_upwards [scaleT_log,hY (C:=C) he he' hδ hc] with t ht h q g inst j
  have hf := diagWave_fourth (gridMap g.n) (freezeStep Y) (scaleT t) z
    (q.F g.n j) (h q g j)
  have hs := q.F_mass_lower ht.1 he he' g.level g.size
  have hp := q.density_pos ht.1
  have hm : 0 ≤ totalMass (q.F g.n) := le_trans (by positivity) hs
  exact ⟨diagWave_two q g.n j hD.le hp hs hf,hf.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith) hm) (by positivity))⟩

lemma wave_two (f g : G → ℂ) {a : ℝ} (h : ∀ χ,
    ‖fiberFourier g χ‖^2 ≤ a*‖fiberFourier f χ‖^2) :
    (∑ x, ‖g x‖^2) ≤ a * ∑ x, ‖f x‖^2 := by
  rw [← fiber_fourier_parseval f,← fiber_fourier_parseval g,mul_expect]
  exact expect_le_expect fun χ _ => h χ

lemma wave_bound (f g : G → ℂ) (w : AddChar G ℂ → ℝ) {a : ℝ}
    (hw : ∀ χ, |w χ| ≤ a) (h : ∀ χ, fiberFourier g χ = (w χ:ℂ) * fiberFourier f χ) :
    (∑ x, ‖g x‖^2) ≤ a^2 * ∑ x, ‖f x‖^2 := by
  refine wave_two f g fun χ => ?_
  rw [h,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw χ) 2) (sq_nonneg _)

lemma wave_error (f g : G → ℂ) (w y : AddChar G ℂ → ℝ) {a : ℝ}
    (hw : ∀ χ, (w χ-y χ)^2 ≤ a) (h : ∀ χ, fiberFourier g χ = (w χ:ℂ) * fiberFourier f χ) :
    (∑ x, ‖g x - wedgeInv (fun χ => (y χ:ℂ) * fiberFourier f χ) x‖^2) ≤
      a * ∑ x, ‖f x‖^2 := by
  refine wave_two f (fun x => g x - wedgeInv (fun χ => (y χ:ℂ) * fiberFourier f χ) x)
    fun χ => ?_
  have hs (u : G → ℂ) : fiberFourier (fun x => g x - u x) χ =
      fiberFourier g χ - fiberFourier u χ := by
    simp only [fiberFourier,sub_mul,sum_sub_distrib]
  rw [hs,h,wedge_fourier_inv,← sub_mul,← Complex.ofReal_sub,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_right (hw χ) (sq_nonneg _)

end Window
end
end Seven
end

-- WindowBands
section
open Finset Filter NumberField CMGold Real
open scoped Classical BigOperators ComplexConjugate
namespace Seven
noncomputable section
namespace Window
open Aux WedgeGrid ConeSelection

variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
    {Δ : AddSubgroup O} {b θ : ℝ} {D m N k T n A h r : ℕ}
    [NeZero k] [NeZero N]
    {γ C₀ ε δ c C t : ℝ} {z : O} {S : Finset ℕ}

def capHeight (t : ℝ) := exp (0.003*t^100)

lemma cap_pos (t : ℝ) : 0 < capHeight t := exp_pos _

lemma base_band (hm : 0 < m) (z : O) :
    ∀ᶠ t : ℝ in atTop, ∀ {G : Type} [AddCommGroup G] [Fintype G] {ε δ c C : ℝ} {h : ℕ} {S : Finset ℕ}
      (q : ConeSelection m z ε δ c C (scaleT t) h S) (φ : O →+ G) (i j : Fin 6),
      i ≠ j → Band φ q.lattice (capHeight t) 1 (fun χ =>
        edgeSymbol φ z (positions realPeriod) (unitPool m (scaleT t)) χ i j) := by
  filter_upwards [label_height hm z,eventually_ge_atTop (0:ℝ)]
    with t ht ht' G g₁ g₂ ε δ c C h S q φ i j hij
  let U := unitPool m (scaleT t)
  have hu : U.Nonempty := (unit_nonempty m (scaleT t)).elim fun l =>
    ⟨_,mem_image_of_mem _ l.property⟩
  apply Band.avg U hu (cap_pos _).le
  intro u hU
  refine Band.char _ _ _ (unitPool_lattice (splitTuple q.φ) m (scaleT t)
    z _ starO_position _ _ _ hU) ?_
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hU
  exact (ht ⟨(i,j),hij⟩ ⟨l,hl⟩).trans
    (exp_le_exp.mpr (by linarith [pow_nonneg ht' 100]))

lemma wedge_height (A : ℕ) (hm : 0 < m) (z : O) :
    ∀ᶠ t : ℝ in atTop, ∀ {k N : ℕ} [NeZero k] {γ C₀ : ℝ}
      (W : WedgeGrid m k N γ C₀), γ ≤ 1 → (W.V.card:ℝ) ≤ t^(A+1) →
      ∀ g ∈ unitSquare m (scaleT t), ∀ l i b e,
      ht (displacement z (positions realPeriod) b e
        ((unitScale m g:O) * wedgeUnits m W.h l i)) ≤ capHeight t := by
  let a := positions realPeriod
  let f := fun p : Fin 6 × Fin 6 => 2 * geoConst K * ‖emb (z * (a p.2 - a p.1))‖
  obtain ⟨B, hB⟩ := (Set.finite_range f).bddAbove
  have h := (tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop
    (by norm_num : (0:ℝ) < 0.001)
  filter_upwards [scaleT_log,small_power (A+1),
    (tendsto_exp_atTop.comp h).eventually (eventually_ge_atTop B),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (1000:ℝ))]
    with t hT hp hz ht' k N inst γ C₀ W hγ hv g hg l i b e
  let R := exp (0.001*t^100)
  have hw : 0 < R := exp_pos _
  have hw' : 1 ≤ R := one_le_exp (by linarith)
  have hk : (1:ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have hle : 2 * geoConst K * ‖emb (z*(a e-a b))‖ ≤ R :=
    (hB (Set.mem_range_self (b,e))).trans hz
  have hU : ‖emb (unitScale m g : O)‖ ≤ R := by
    refine (pi_norm_le_iff_of_nonneg hw.le).mpr fun σ =>
      (unitSquare₂_conjugates_small hm (unitSquare_sub _ _ hg) σ.embedding).trans ?_
    exact exp_le_exp.mpr (by linarith only [hT.2.2,ht'])
  have hV : ‖emb (wedgeUnits m W.h l i)‖ ≤ R := by
    refine (pi_norm_le_iff_of_nonneg hw.le).mpr fun σ =>
      (unitScale_emb_le_cubicHeight _ _ σ).trans ((W.height l i).trans ?_)
    refine le_trans ?_ (hv.trans hp.2)
    rw [W.rows,Nat.cast_pow,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hk
    push_cast
    linarith [mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg (α:=ℝ) N)]
  have h' : ‖emb ((unitScale m g:O)*wedgeUnits m W.h l i-1)‖ ≤ 2*(R*R) := by
    rw [emb_sub,emb_one,emb_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    have hu := (norm_mul_le _ _).trans (mul_le_mul hU hV (norm_nonneg _) hw.le)
    linarith [one_le_mul_of_one_le_of_one_le hw' hw']
  refine (ht_le_norm_emb _).trans ?_
  rw [displacement,emb_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left h' (norm_nonneg _))) (geoConst_pos K).le).trans ?_
  refine le_trans (le_of_eq (by unfold a; ring)) ((mul_le_mul_of_nonneg_right hle
    (mul_nonneg hw.le hw.le)).trans ?_)
  unfold R capHeight
  rw [← exp_add,← exp_add]
  exact exp_le_exp.mpr (by linarith)

lemma local_band (A : ℕ) (hm : 0 < m) (z : O) :
    ∀ᶠ t : ℝ in atTop, ∀ {G : Type} [AddCommGroup G] [Fintype G] {ε δ c C : ℝ} {h : ℕ} {S : Finset ℕ}
      (q : ConeSelection m z ε δ c C (scaleT t) h S)
      {k N : ℕ} [NeZero k] [NeZero N] {γ C₀ : ℝ} (W : WedgeGrid m k N γ C₀),
      γ ≤ 1 → (W.V.card:ℝ) ≤ t^(A+1) → ∀ g ∈ unitSquare m (scaleT t),
      ∀ (φ : O →+ G) (i j : Fin 6),
      Band φ q.lattice (capHeight t) 1 (fun χ => localArray W φ z g χ i j) := by
  filter_upwards [wedge_height A hm z] with t ht G g₁ g₂ ε δ c C h S q k N inst inst' γ C₀ W hγ hW
    g hg φ i j
  unfold localArray wedgeLayer
  apply Band.avg univ univ_nonempty (cap_pos _).le
  intro l _
  apply Band.avg univ univ_nonempty (cap_pos _).le
  intro x _
  refine Band.char φ q.lattice _ ?_ (ht W hγ hW g hg l x i j)
  have hmem (b : ℤ × ℤ) :
      displacement z (positions realPeriod) i j (unitScale m b : O) ∈ q.lattice :=
    coneLattice_displacement (splitTuple q.φ) _ starO_position (starO_unitScale _ _)
      ((coneE_mem _ _).mp (unitScale_frozen m b)).2 i j
  simpa only [unitScale_mul,Units.val_mul,wedgeUnits] using hmem (g+W.h l x)

def slots := Fintype.card Features

def levelPrice (θ : ℝ) := (1/threshold θ)*2

def testPrice (θ R : ℝ) := (1+levelPrice θ ^ 2)*(1+R)

def startRadius (D : ℕ) (θ : ℝ) :=
  100 + slots + ⌈gateLip D (threshold θ)^2 * slots⌉₊

def degree (r : ℕ) := r^24

lemma degree_pos (hr : startRadius D θ ≤ r) : degree r ≠ 0 := by
  have h : 0 < r := by unfold startRadius at hr; omega
  exact pow_ne_zero _ h.ne'

lemma start_large (hr : startRadius D θ ≤ r) :
    100 ≤ (r:ℝ) ∧ (slots:ℝ) ≤ r ∧ gateLip D (threshold θ)^2 * slots ≤ (r:ℝ) := by
  unfold startRadius at hr
  refine ⟨by exact_mod_cast (by omega : 100 ≤ r),by exact_mod_cast (by omega : slots ≤ r),?_⟩
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))

lemma poly_budget (hr : startRadius D θ ≤ r) :
    gateLip D (threshold θ)^2 * slots / (degree r:ℝ) ≤ 1/(r:ℝ)^20 := by
  obtain ⟨h,_,h'⟩ := start_large hr
  have hr₁ : 1 ≤ (r:ℝ) := by linarith
  have hp : 0 < (r:ℝ) := by linarith
  rw [degree,Nat.cast_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right h' (by positivity)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ hr₁ (by decide)

lemma fee_budget (hr : startRadius D θ ≤ r) :
    (((3:ℝ)^degree r)^slots)^4 ≤ exp ((r:ℝ)^400) := by
  obtain ⟨h,h',_⟩ := start_large hr
  have hr₁ : 1 ≤ (r:ℝ) := by linarith
  have hp : 0 < (r:ℝ) := by linarith
  have hh : (3:ℝ) ≤ exp 2 := by linarith [add_one_le_exp 2]
  refine (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hh _) _) _).trans ?_
  rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,exp_le_exp,degree,Nat.cast_pow]
  push_cast
  have h₁ : (8:ℝ) ≤ r := by linarith
  calc
    _ = 8 * slots * (r:ℝ)^24 := by ring
    _ ≤ (r:ℝ) * r * (r:ℝ)^24 :=
      mul_le_mul_of_nonneg_right (mul_le_mul h₁ h' (by positivity) hp.le) (by positivity)
    _ ≤ _ := by rw [← sq,← pow_add]; exact pow_le_pow_right₀ hr₁ (by decide)

theorem support_budget :
    ∀ᶠ t : ℝ in atTop, ∀ {D r : ℕ} {θ : ℝ}, startRadius D θ ≤ r → (r:ℝ)^2400 ≤ t →
      (slots:ℝ) * (degree r * (capHeight t+capHeight t)) + (capHeight t+capHeight t)
        ≤ (inner t:ℝ)/2 := by
  filter_upwards [small_power 1,(tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
    (eventually_ge_atTop (1000:ℝ))] with t ht hh D r θ hr hrt
  obtain ⟨h,h',_⟩ := start_large hr
  have hr₁ : 1 ≤ (r:ℝ) := by linarith
  have hp : 0 < (r:ℝ) := by linarith
  have ht₁ : (r:ℝ)^26 ≤ exp (0.001*t^100) := by
    rw [pow_one] at ht
    exact (pow_le_pow_right₀ hr₁ (by decide : 26 ≤ 2400)).trans (hrt.trans ht.2)
  have h₁ : 1 ≤ (r:ℝ)^25 := one_le_pow₀ hr₁
  have h₂ : (slots:ℝ)*degree r ≤ (r:ℝ)^25 := by
    rw [degree,Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right h' (by positivity)).trans_eq (by ring)
  have h₃ : 4*((slots:ℝ)*degree r+1) ≤ (r:ℝ)^26 := by
    rw [pow_succ]
    linarith only [h₂,h₁,mul_le_mul_of_nonneg_left h (show 0 ≤ (r:ℝ)^25 by positivity)]
  rw [le_div_iff₀' (by norm_num)]
  refine le_trans (b := 4*((slots:ℝ)*degree r+1)*capHeight t) (le_of_eq (by ring)) ?_
  refine (mul_le_mul_of_nonneg_right (h₃.trans ht₁) (cap_pos _).le).trans ?_
  rw [capHeight,← exp_add]
  exact slide_floor (by linarith) (by linarith)

lemma testPrice_bounds {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    0 < testPrice θ R ∧ R ≤ testPrice θ R ∧
    levelPrice θ^2 * R ≤ testPrice θ R ∧
    levelPrice θ^4 * R ≤ testPrice θ R ^ 2 := by
  unfold testPrice
  refine ⟨by positivity,?_,?_,?_⟩
  · exact (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))
  · exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (le_add_of_nonneg_left zero_le_one) hR.le (by positivity)
  rw [mul_pow,show levelPrice θ^4 = (levelPrice θ^2)^2 by ring]
  exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) 2)
    (by nlinarith) hR.le (by positivity)

lemma prepared_numeric {R M p : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hp : 0 ≤ p)
    (hr : startRadius D θ ≤ r) :
    (levelPrice θ * (3^degree r)^slots)^4 * (R*M*p^3) ≤
      exp ((r:ℝ)^400)*testPrice θ R^2*M*p^3 := by
  rw [mul_pow]
  calc
    _ = (((3:ℝ)^degree r)^slots)^4 * (levelPrice θ^4 * R) * M * p^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (fee_budget hr) (testPrice_bounds hR θ).2.2.2
        (by positivity) (by positivity)) hM) (by positivity)

def bandRadius (r : ℕ) (t : ℝ) := (slots:ℝ) * (degree r * (capHeight t+capHeight t))

lemma prepared_of_wave (q : ConeSelection m z ε δ c C (scaleT t) h S)
    [Fintype (Γ n)] (j : Fin 6) (f : Γ n → ℂ) (w y : AddChar (Γ n) ℂ → ℝ)
    {R : ℝ} (hR : 0 < R) (hM : 0 ≤ totalMass (q.F n)) (hp : 0 ≤ q.density)
    (hr : startRadius D θ ≤ r)
    (hb : bandRadius r t + (capHeight t+capHeight t) ≤ (inner t:ℝ)/2)
    (hX : Band (gridMap n) q.lattice (capHeight t+capHeight t) 1
      (fun χ => (powerMean (edgeSymbol (gridMap n) z (positions realPeriod)
        (unitPool m (scaleT t)) χ):ℂ)))
    (hy : Band (gridMap n) q.lattice (bandRadius r t) (levelPrice θ * (3^degree r)^slots)
      (fun χ => (y χ:ℂ)))
    (hw : ∀ χ, |w χ| ≤ levelPrice θ) (he : ∀ χ, (w χ-y χ)^2 ≤ 1/(r:ℝ)^20)
    (hh : ∀ χ, fiberFourier f χ = (w χ:ℂ) *
      fiberFourier (diagWave (gridMap n) m (scaleT t) z (q.F n j)) χ)
    (h₂ : (∑ x, ‖diagWave (gridMap n) m (scaleT t) z (q.F n j) x‖^2) ≤
      R * totalMass (q.F n) * q.density)
    (h₄ : (∑ x, ‖diagWave (gridMap n) m (scaleT t) z (q.F n j) x‖^4) ≤
      R * totalMass (q.F n) * q.density^3) : Prepared q n t r (testPrice θ R) f := by
  let P := diagWave (gridMap n) m (scaleT t) z (q.F n j)
  refine ⟨wedgeInv (fun χ => (y χ:ℂ)*fiberFourier P χ),?_,?_,?_,?_⟩
  · intro x hx a ha hta
    have hv := (hy.mul hX).vanish (fun w => (q.F n j w:ℂ)) (x+gridMap n a)
    have hs (u) (hu : u ∈ q.lattice)
        (ht : ht u ≤ bandRadius r t + (capHeight t+capHeight t)) :
        (q.F n j (x+gridMap n a-gridMap n u):ℂ) = 0 := by
      rw [add_sub_assoc,← map_sub,q.sel_outside j x hx ((ht_sub_le a u).trans
        (by linarith only [hta,hb,ht])) (q.lattice.sub_mem ha hu),Complex.ofReal_zero]
    simpa only [P,diagWave,wedge_fourier_inv,realTransform,mul_assoc] using hv hs
  · refine (wave_bound P f w hw hh).trans ((mul_le_mul_of_nonneg_left h₂
      (sq_nonneg _)).trans ?_)
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (testPrice_bounds hR θ).2.2.1 hM) hp
  · refine (wave_error P f w y he hh).trans ((mul_le_mul_of_nonneg_left h₂
      (by positivity)).trans ?_)
    rw [one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (testPrice_bounds hR θ).2.1 hM) hp) (by positivity)
  exact (hy.fourth P).trans ((mul_le_mul_of_nonneg_left h₄
    (by positivity)).trans (prepared_numeric hR hM hp hr))

set_option maxHeartbeats 700000 in
theorem packet_prepared (q : ConeSelection m z ε δ c C (scaleT t) h S)
    [Fintype (Γ n)] (W : WedgeGrid m k N γ C₀) (g : ℤ × ℤ)
    (j : Fin 6) (i l : Fin D) {a : ℝ} (ha : |a| ≤ 1) (hθ : 0 < θ)
    {R : ℝ} (hR : 0 < R) (hM : 0 ≤ totalMass (q.F n)) (hp : 0 ≤ q.density)
    (hr : startRadius D θ ≤ r)
    (hb : bandRadius r t + (capHeight t+capHeight t) ≤ (inner t:ℝ)/2)
    (hA : ∀ u v, u ≠ v → Band (gridMap n) q.lattice (capHeight t) 1 (fun χ =>
      edgeSymbol (gridMap n) z (positions realPeriod) (unitPool m (scaleT t)) χ u v))
    (hL : ∀ u v, Band (gridMap n) q.lattice (capHeight t) 1 (fun χ =>
      localArray W (gridMap n) z g χ u v))
    (h₂ : (∑ x, ‖diagWave (gridMap n) m (scaleT t) z (q.F n j) x‖^2) ≤
      R * totalMass (q.F n) * q.density)
    (h₄ : (∑ x, ‖diagWave (gridMap n) m (scaleT t) z (q.F n j) x‖^4) ≤
      R * totalMass (q.F n) * q.density^3) :
    let F := layerTest (q.F n j) (gateLevel D) (packet W (gridMap n) z (scaleT t) D θ g)
    Prepared q n t r (testPrice θ R) (paired (F i) (F l) a) := by
  intro F
  have ht : 0 < threshold θ := by unfold threshold; positivity
  let x := moments W (gridMap n) z (scaleT t) g
  let f := coeff (threshold θ) i l a
  have hC := coeff_abs ht i l ha
  have hX := feature_bands (base_unit (gridMap n) m (scaleT t) z)
    (local_unit W (gridMap n) z g) (cap_pos _).le hA hL
  refine prepared_of_wave q j _ (fun χ => f (x χ))
    (fun χ => interpolate (degree r) f (x χ)) hR hM hp hr hb
    (power_band (cap_pos _).le hA)
    (interpolation_band (add_nonneg (cap_pos _).le (cap_pos _).le) x hX hC (degree r))
    (fun _ => hC _) ?_ (packet_wave _ _ _ _ hθ _ _ _ _ _)
    h₂ h₄
  intro χ
  exact (poly_error (degree_pos hr) (coeff_lip ht i l ha) (x χ)).trans (poly_budget hr)

end Window
end
end Seven
end

-- WindowTelescope
section
open Finset NumberField CMGold Filter Real
open scoped Classical BigOperators
namespace Seven
noncomputable section
namespace Window
open ConeSelection WedgeGrid

variable {L Y n m : ℕ} {θ H η ε δ c C t : ℝ} {z : O}

lemma radius_top : Tendsto (fun L : ℕ => (screenRadius L:ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_ceil _) (tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)

private lemma layer_upper :
    ∀ᶠ L : ℕ in atTop, (((L+1:ℕ):ℝ)^1000) ≤ (screenRadius L:ℝ)/2 := by
  have hh : Tendsto (fun L : ℕ => ((L+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  filter_upwards [((tendsto_exp_div_pow_atTop 1000).comp hh).eventually
    (eventually_ge_atTop (2*exp 1))] with L h
  have hh' : 2*exp 1 * (((L+1:ℕ):ℝ)^1000) ≤ exp ((L+1:ℕ):ℝ) :=
    (le_div_iff₀ (by positivity)).mp h
  rw [Nat.cast_add,Nat.cast_one,exp_add] at hh'
  have haux (x : ℝ) (hx : 2*exp 1*x ≤ exp L*exp 1) : x ≤ exp L/2 := by
    apply le_of_mul_le_mul_left _ (exp_pos 1)
    linarith only [hx]
  have h₁ := haux (((L:ℝ)+1)^1000) hh'
  rw [Nat.cast_add,Nat.cast_one]
  exact h₁.trans (div_le_div_of_nonneg_right (Nat.le_ceil _) (by norm_num))

private lemma large_room {x r : ℝ} (hx : 100000 ≤ x) (hr : 0 < r) (hr' : r ≤ exp (x+1))
    {a : ℝ} (ha : x^1000 ≤ a) : exp (-sqrt a) ≤ 1/(2*r^40026) := by
  have h₁ : (1:ℝ) ≤ x := by linarith
  have hs : x^2 ≤ sqrt a := by
    rw [← sqrt_sq (sq_nonneg x)]
    exact Real.sqrt_le_sqrt (le_trans (by rw [← pow_mul])
      ((pow_le_pow_right₀ h₁ (by decide : 2*2 ≤ 1000)).trans ha))
  rw [Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have h₂ : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (mul_le_mul h₂ (pow_le_pow_left₀ hr.le hr' 40026) (by positivity)
    (exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  nlinarith only [hx,hs,h₁,mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ x)]

private lemma label_small :
    ∀ᶠ L : ℕ in atTop, ∀ a : ℝ, (L:ℝ)^1000 ≤ a →
      exp (-sqrt a) ≤ 1/(2*(screenRadius L:ℝ)^40026) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (100000:ℝ))]
    with L hL a ha
  have hu : exp L ≤ (screenRadius L:ℝ) := Nat.le_ceil _
  refine large_room hL ((exp_pos _).trans_le hu) ?_ ha
  refine (Nat.ceil_lt_add_one (exp_pos (L:ℝ)).le).le.trans ?_
  rw [Real.exp_add]
  have hx : 0 ≤ (L:ℝ) := by positivity
  nlinarith only [Real.add_one_le_exp 1,Real.add_one_le_exp L,hx,exp_pos (L:ℝ)]

private lemma cutoff_log (D A : ℕ) :
    ∀ᶠ t : ℝ in atTop,∀ p : ℕ,p ≤ cutoff D A t → log (p:ℝ) ≤ (log (t^100))^2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (power D A:ℝ))] with t ht h p hp
  have hl := log_nonneg ht
  by_cases hz : p = 0
  · simp [hz]
    positivity
  refine (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))
    ((Nat.cast_le.mpr hp).trans (Nat.floor_le (by positivity : 0 ≤ t^power D A)))).trans ?_
  rw [Real.log_pow,Real.log_pow]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right h hl,sq_nonneg (log t)]

def Fits (r₀ : ℕ) (θ : ℝ) (L : ℕ) : Prop :=
  let r := screenRadius L
  r₀ ≤ r ∧ 20000 ≤ (r:ℝ) ∧ collisionCost 20000 ≤ r ∧
    1/(r:ℝ) ≤ θ ∧ 1 ≤ θ^10*r ∧
    (∀ J : Finset (Ideal O),∀ P ∈ screenLayer J L,
      exp (-sqrt (log (Ideal.absNorm P))) ≤ 1/(2*(r:ℝ)^40026)) ∧
    (∀ J : Finset (Ideal O),(∀ P∈J, Prime P) →
      ((screenLayer J L).card:ℝ)*36 ≤ exp r)

lemma fits_eventually (r₀ : ℕ) (hθ : 0 < θ) :
    ∀ᶠ L : ℕ in atTop, Fits r₀ θ L := by
  filter_upwards [radius_top.eventually (eventually_ge_atTop (r₀:ℝ)),
    radius_top.eventually (eventually_ge_atTop 20000),
    radius_top.eventually (eventually_ge_atTop (collisionCost 20000)),
    radius_top.eventually (eventually_ge_atTop (1/θ)),
    radius_top.eventually (eventually_ge_atTop (1/θ^10)),
    radius_top.eventually sample_card,layer_upper,label_small] with L h₀ h₁ h₂ h₃ h₄ hc h₅ h₆
  have hh : 0 < (screenRadius L:ℝ) := lt_of_lt_of_le (by norm_num) h₁
  refine ⟨Nat.cast_le.mp h₀,h₁,h₂,?_,(div_le_iff₀' (by positivity)).mp h₄,?_,?_⟩
  · exact (div_le_iff₀ hh).mpr ((div_le_iff₀' hθ).mp h₃)
  · exact fun J P hP => h₆ _ (strip_mem.mp hP).2.1
  · have hh' (a b : ℝ) (hb : b ≤ (screenRadius L:ℝ)/2) (J : Finset (Ideal O))
        (hp : ∀ P∈J,Prime P) : ((strip J a b).card:ℝ)*36 ≤ exp (screenRadius L) :=
      hc _ (fun P hP => ⟨hp P (strip_mem.mp hP).1,(strip_mem.mp hP).2.2.le.trans hb⟩)
    exact hh' _ _ h₅

private lemma chosen_good (q : FiberShell (freezeStep Y) z ε δ c C t)
    {s : ℝ} (hs : exp s ≤ Y) (D A : ℕ)
    (hh : ∀ p : ℕ,p ≤ cutoff D A t → log (p:ℝ) ≤ (log (t^100))^2) :
    ∀ P ∈ q.selGood (cutoff D A t), Prime P ∧ s ≤ log (Ideal.absNorm P) ∧
      log (Ideal.absNorm P) ≤ (log (t^100))^2 ∧ P ∉ q.selFixed := by
  intro P hp
  obtain ⟨h₁,h₂,h₃,_⟩ := q.selGood_properties hp
  exact ⟨h₁,(le_log_iff_exp_le (Nat.cast_pos.mpr (absNorm_pos h₁.ne_zero))).mpr
    (hs.trans (Nat.cast_le.mpr h₂.le)),hh _ h₃,(mem_sdiff.mp (mem_filter.mp hp).1).2⟩

private lemma mass_nn (q : FiberShell m z ε δ c C t) (b : UnitGridChoice q)
    (n : ℕ) [Fintype (Γ n)] : 0 ≤ totalMass (q.F n) := by
  let _ : Finite (Γ b.n) := b.finite
  let _ : Fintype (Γ b.n) := Fintype.ofFinite _
  rw [q.F_mass,← q.F_mass (n := b.n)]
  exact sum_nonneg fun i _ => sum_nonneg fun x _ => by
    rcases q.F_indicator (q.cell_injective b.inj) i x with h|h <;> simp [h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem screen_energy (hz : z ≠ 0) (hθ : 0 < θ) (hH : 0 < H) (hη : 0 < η) (r₀ : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ (D A : ℕ) {ε δ : ℝ}, 0 < ε → ε ≤ 1/1000 → 0 < δ →
      ∀ (c C : ℝ), ∀ᶠ t : ℝ in atTop,
      ∀ (q : FiberShell (freezeStep Y) z ε δ c C t) (b : UnitGridChoice q)
        {n : ℕ} [Fintype (Γ n)], b.n ≤ n → ∀ (j : Fin 6) (f : Γ n → ℂ),
      OnEdges n (freezeStep Y) (scaleT t) z θ f →
      (∀ r ≥ r₀,(r:ℝ)^2400 ≤ t → Prepared q n t r H f) →
      let J := q.selGood (cutoff D A t)
      |(∑ x, q.selMask n (inner t) J j x * ‖f x‖^2) -
        primeDensity J * (∑ x,q.selMask n (inner t) ∅ j x * ‖f x‖^2)| ≤
        η*primeDensity J*totalMass (q.F n)*q.density := by
  obtain ⟨Lstar,hstar⟩ := screen_telescope
  obtain ⟨L₀,hL⟩ := eventually_atTop.mp (fits_eventually r₀ hθ)
  obtain ⟨N,hn,hn',hn'',hu⟩ := ((eventually_ge_atTop Lstar).and
    ((eventually_ge_atTop L₀).and ((eventually_ge_atTop 100).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (100*H/η)))))).exists
  have he' : 100*H * exp (-9*N) ≤ η := by
    have h₁ : 100*H ≤ (N:ℝ)*η := (div_le_iff₀ hη).mp hu
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm η]
    exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (9*(N:ℝ))]) hη.le)
  filter_upwards [eventually_ge_atTop (nrm z),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp ((N:ℝ)^1000)))]
    with Y hY hY' D A ε δ hε hε' hδ c C
  filter_upwards [hstar (freezeStep Y) z hε hε' hδ c C,unit_screen hz hY,
    scaleT_log,cutoff_log D A,eventually_ge_atTop (1:ℝ)] with t hs ht hT hc ht' q b n inst hbn j f hf hp
  let J := q.selGood (cutoff D A t)
  have hJ := chosen_good q (s := (N:ℝ)^1000) hY' D A hc
  have hh (L : ℕ) (hNL : N ≤ L) (h : (screenLayer J L).Nonempty) :
      q.ScreenTest n t (screenRadius L) j (screenLayer J L) H f := by
    obtain ⟨hr,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hL L (hn'.trans hNL)
    have hrt := (layer_budget (hn''.trans hNL) ht'
      (strip_lower h (fun P hP => (hJ P hP).2.2.1))).2
    exact ht q j f h₁ h₂ hrt h₃ h₄ (filter_subset _ J)
      (h₆ J (fun P hP => (hJ P hP).1)) (h₅ _) hf (hp _ hr hrt)
  refine (hs N hn q b hbn j J hH f hJ hh).trans ?_
  have hd := (q.density_pos hT.1).le
  have hm := mass_nn q b n
  have hρ : 0 ≤ primeDensity J := (primeDensity_pos (fun P hP => (hJ P hP).1)).le
  calc
    _ = (100*H*exp (-9*N))*primeDensity J*totalMass (q.F n)*q.density := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he' hρ) hm) hd

private lemma polar_identity (f g : ℂ) :
    (star f * g).re = (‖f+g‖^2 - ‖f-g‖^2)/4 := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.normSq_apply]
  simp
  ring

private lemma polar_sum {Ω : Type*} [Fintype Ω] (u : Ω → ℝ) (f g : Ω → ℂ) :
    (∑ x,u x * (star (f x) * g x).re) =
      ((∑ x,u x * ‖(f+g) x‖^2) - (∑ x,u x * ‖(f-g) x‖^2))/4 := by
  simp only [polar_identity,Pi.add_apply,Pi.sub_apply,← mul_div_assoc,mul_sub,
    sum_sub_distrib,← sum_div]

theorem screen_polar (hz : z ≠ 0) (hθ : 0 < θ) (hH : 0 < H) (hη : 0 < η) (r₀ : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ (D A : ℕ) {ε δ : ℝ}, 0 < ε → ε ≤ 1/1000 → 0 < δ →
      ∀ (c C : ℝ), ∀ᶠ t : ℝ in atTop,
      ∀ (q : FiberShell (freezeStep Y) z ε δ c C t) (b : UnitGridChoice q)
        {n : ℕ} [Fintype (Γ n)], b.n ≤ n → ∀ (j : Fin 6) (f g : Γ n → ℂ),
      OnEdges n (freezeStep Y) (scaleT t) z θ (f+g) →
      OnEdges n (freezeStep Y) (scaleT t) z θ (f-g) →
      (∀ r ≥ r₀,(r:ℝ)^2400 ≤ t → Prepared q n t r H (f+g)) →
      (∀ r ≥ r₀,(r:ℝ)^2400 ≤ t → Prepared q n t r H (f-g)) →
      let J := q.selGood (cutoff D A t)
      |(∑ x, q.selMask n (inner t) J j x * (star (f x)*g x).re) -
        primeDensity J * (∑ x,q.selMask n (inner t) ∅ j x * (star (f x)*g x).re)| ≤
        η*primeDensity J*totalMass (q.F n)*q.density := by
  filter_upwards [screen_energy hz hθ hH hη r₀] with Y hY D A ε δ hε hε' hδ c C
  filter_upwards [hY D A hε hε' hδ c C] with t h q b n inst hn j f g hu hv hu' hv'
  have h₁ := abs_le.mp (h q b hn j (f+g) hu hu')
  have h₂ := abs_le.mp (h q b hn j (f-g) hv hv')
  dsimp only
  rw [polar_sum,polar_sum,abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

end Window
end
end Seven
end

-- WindowFinish
section
open Finset Filter NumberField CMGold
open scoped Classical BigOperators
namespace Seven
noncomputable section
namespace Window
open WedgeGrid ConeSelection

variable {G : Type} [Fintype G] {D m n Y M T h A : ℕ}
    {θ ε δ c C t : ℝ} {z : O} {S : Finset ℕ}

lemma sum_gram (b : Fin D → Fin D → ℝ) (f : Fin D → G → ℂ) (u : G → ℝ) :
    (∑ x,u x * gramValue b (fun i => f i x)) =
      ∑ i, ∑ j, b i j * ∑ x,u x * (star (f i x) * f j x).re := by
  simp only [gramValue,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

lemma gram_transfer {b : Fin D → Fin D → ℝ} (hb : RealGram b)
    (f : Fin D → G → ℂ) {u v w : G → ℝ} (hu : ∀ x,u x ≤ v x) (hw : ∀ x,w x ≤ 1)
    {ρ V L : ℝ} (hρ : 0 ≤ ρ) (hV : 0 ≤ V) (_hL : 0 ≤ L)
    (hk : ∀ i j, |b i j| ≤ V)
    (h : ∀ i j, |(∑ x,v x * (star (f i x) * f j x).re) -
      ρ * (∑ x,w x * (star (f i x) * f j x).re)| ≤ L) :
    (∑ x, u x * gramValue b (fun i => f i x)) ≤
      ρ * (∑ x, gramValue b (fun i => f i x)) + (D:ℝ)^2 * V*L := by
  have hh : (∑ x, v x * gramValue b (fun i => f i x)) -
      ρ * (∑ x, w x * gramValue b (fun i => f i x)) ≤ (D:ℝ)^2 * V*L := by
    rw [sum_gram,sum_gram,mul_sum,← sum_sub_distrib]
    refine le_trans (b:=∑ _ : Fin D, ∑ _ : Fin D,V*L) ?_ (le_of_eq (by simp;ring))
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm ρ,← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (hk _ _) (h _ _) (abs_nonneg _) hV
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hu x)
    (hb.complex _)).trans ?_
  rw [sub_le_iff_le_add'] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (sum_le_sum fun x _ => mul_le_of_le_one_left (hb.complex _) (hw x)) hρ) le_rfl)

lemma gram_entry {b : Fin D → Fin D → ℝ} (hb : RealGram b) (hs : ∀ i j,b i j = b j i)
    {p : ℝ} (hp : 0 ≤ p)
    (hd : ∀ i, (gateLevel D i)^2 * b i i ≤ p * gateLevel D i) (i j : Fin D) :
    |b i j| ≤ D*p := by
  have hk (u : Fin D) : b u u ≤ D * p := by
    have h₁ : 0 < (D:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt u.isLt)
    have h₂ : gateLevel D u * b u u ≤ p := by
      apply le_of_mul_le_mul_left _ (gateLevel_pos u)
      rw [← mul_assoc,← sq,mul_comm (gateLevel D u) p]
      exact hd u
    apply le_of_mul_le_mul_left _ (gateLevel_pos u)
    refine h₂.trans ?_
    rw [gateLevel,← mul_assoc, mul_assoc _ _ (D:ℝ),inv_mul_cancel₀ h₁.ne',mul_one]
    exact le_mul_of_one_le_left hp (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have h₁ := hb.off hs i j 1 1
  have h₂ := hb.off hs i j 1 (-1)
  rw [abs_le]
  constructor <;> linarith [hk i,hk j]

def transferGap (D : ℕ) := 1/(5000*(D:ℝ)^3)

lemma transferGap_pos (D : ℕ) [NeZero D] : 0 < transferGap D := by
  have hd := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  unfold transferGap
  positivity

lemma transfer_budget [NeZero D] {p ρ P M : ℝ}
    (hp : 0 ≤ p) (hM : 0 ≤ M) (hρ : ρ*P ≤ 4.87*p) :
    (D:ℝ)^2 * ((D:ℝ)*P) * (transferGap D * ρ * M * p) ≤ p^2*M/500 := by
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  calc
    _ = (ρ*P)*M*p/5000 := by unfold transferGap; field_simp
    _ ≤ (4.87*p)*M*p/5000 := by gcongr
    _ ≤ p^2*M/500 := by linarith [mul_nonneg (sq_nonneg p) hM]

lemma mask_compare (q : ConeSelection m z ε δ c C T h S)
    (n d : ℕ) (j : Fin 6) {J I : Finset (Ideal O)} (hsub : I ⊆ J) (x : Γ n) :
    q.selMask n d J j x ≤ q.selMask n d I j x := by
  unfold selMask liftWeights
  refine sum_le_sum fun y _ => ?_
  split
  · dsimp only
    split
    · rename_i h
      rw [ite_eq_left (fun P hP => h P (hsub hP))]
    split <;> norm_num
  exact le_rfl

lemma screen_bound [NeZero D] (q : ConeSelection (freezeStep Y) z ε δ c C (scaleT t) h S)
    [Fintype (Γ n)] (j : Fin 6) (φ : AddChar (Γ n) ℂ → Fin D → ℝ)
    (hf : ∀ i, (gateLevel D i)^2 * cov M D t i i ≤ price M t * gateLevel D i)
    (hn : h + 4 * inner t < n) (hp : 0 ≤ q.density) (hm : 0 ≤ totalMass (q.F n))
    (hρ : primeDensity (q.selGood M) * price M t ≤ 4.87 * q.density)
    (h : let f := layerTest (q.F n j) (gateLevel D) φ
      ∀ i l, |(∑ x, q.selMask n (inner t) (q.selGood M) j x * (star (f i x)*f l x).re) -
        primeDensity (q.selGood M) * (∑ x, q.selMask n (inner t) ∅ j x *
          (star (f i x)*f l x).re)| ≤ transferGap D * primeDensity (q.selGood M) *
            totalMass (q.F n) * q.density) :
    ScreenBound q M n j φ (primeDensity (q.selGood M)) := by
  have hb : RealGram (cov M D t) := selCov_gram (selUpper_prime _ _) _
  have hs : ∀ i l, cov M D t i l = cov M D t l i := fun _ _ => selCov_symm _ _ _
  have hp' := price_nonneg M t
  have hz : 0 < primeDensity (q.selGood M) :=
    primeDensity_pos fun P hP => (q.selGood_properties hP).1
  have h₀ (x) : q.selMask n (inner t) ∅ j x ≤ 1 := by
    rcases q.selMask_binary j hn ∅ x with h|h <;> simp [h]
  exact (gram_transfer hb _ (mask_compare q n (inner t) j
    (I:=q.selGood M) (J:=q.selSmall M) (filter_subset ..)) h₀ hz.le
    (mul_nonneg (Nat.cast_nonneg D) hp')
    (mul_nonneg (mul_nonneg (mul_nonneg (transferGap_pos D).le hz.le) hm) hp)
    (gram_entry hb hs hp' hf) h).trans (add_le_add le_rfl (transfer_budget hp hm hρ))

omit [Fintype G] in
lemma paired_plus (f g : G → ℂ) : paired f g 1 = f+g := by
  funext x
  simp [paired]

omit [Fintype G] in
lemma paired_minus (f g : G → ℂ) : paired f g (-1) = f-g := by
  funext x
  simp [paired,sub_eq_add_neg]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem screen_tasks (D : ℕ) [NeZero D] (hz : z ≠ 0) (hθ : 0 < θ) :
    ∀ᶠ Y : ℕ in atTop, ∀ (p : Plan (freezeStep Y) D selWalkPower) {ε δ c C : ℝ},
      0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c → ∀ᶠ t : ℝ in atTop,
      ∀ (q : FiberShell (freezeStep Y) z ε δ c C t) (a : UnitGridChoice q)
        [Fintype (Γ a.n)], ScreenTask p q a θ := by
  obtain ⟨R,hR,hdiag⟩ := diagWave_bounds hz
  have ht : 0 < θ/120 := by positivity
  have ht' := (testPrice_bounds hR θ).1
  filter_upwards [hdiag,screen_polar hz ht ht' (transferGap_pos D) (startRadius D θ),
    selGood_density,selGood_main] with Y hs hpol hd hm p ε δ c C he he' hδ hc
  have hy := freezeStep_pos Y
  filter_upwards [hs (C:=C) he he' hδ hc,hpol D p.A he he' hδ c C,base_band hy z,
    local_band p.A hy z,diagonal D,support_budget,slot_level p.A D _ z p.long_int,
    scaleT_log,(tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
      (eventually_ge_atTop (100000:ℝ))]
    with t hE hP hb hl hcov hr hh hT htl q a inst N inst' W _ hW
  let M := cutoff D p.A t
  have hp := q.density_pos hT.1
  have hM : 0 ≤ totalMass (q.F a.n) :=
    le_trans (by positivity) (q.F_mass_lower hT.1 he he' a.level a.size)
  have h₁ : 0 < primeDensity (q.selGood M) :=
    primeDensity_pos fun P hP => (q.selGood_properties hP).1
  have h₂ : 0 < primeDensity (q.selSmall M) :=
    primeDensity_pos fun P hP => (q.selSmall_mem hP).1
  have hρ : primeDensity (q.selGood M) * price M t ≤ 4.87 * q.density := by
    have hu : primeDensity (q.selGood M) ≤ 1.001 * primeDensity (q.selGood M) :=
      le_mul_of_one_le_left h₁.le (by norm_num)
    exact (mul_le_mul_of_nonneg_right hu (price_nonneg M t)).trans (hm q hh.1 hh.2.1)
  have hn := inner_size htl hT.2.1 a.lo
  refine ⟨packet W (gridMap a.n) z (scaleT t) D θ,packet_system _ _ _ _ hθ,
    primeDensity (q.selGood M),h₁.le,(hd q M).trans
      (mul_le_mul_of_nonneg_right (by norm_num) h₂.le),?_⟩
  intro g hg j
  refine screen_bound q j _ (fun i => (hcov i).2 M) hn hp.le hM hρ ?_
  intro f i l
  have hxy (b : ℝ) : OnEdges a.n (freezeStep Y) (scaleT t) z (θ/120)
      (paired (f i) (f l) b) :=
    packet_edges W z (scaleT t) hθ g (q.F a.n j) i l b
  have htst (b : ℝ) (hb' : |b| ≤ 1) (r : ℕ) (h₀ : startRadius D θ ≤ r)
      (hrt : (r:ℝ)^2400 ≤ t) :
      Prepared q a.n t r (testPrice θ R) (paired (f i) (f l) b) := by
    have hF := hE q a j
    exact packet_prepared q W g j i l hb' hθ hR hM hp.le h₀ (hr h₀ hrt)
      (hb q (gridMap a.n)) (hl q W p.long.gamma hW g hg (gridMap a.n)) hF.1 hF.2
  refine hP q a le_rfl j (f i) (f l) ?_ ?_ ?_ ?_
  · rw [← paired_plus]
    exact hxy _
  · rw [← paired_minus]
    exact hxy _
  · rw [← paired_plus]
    exact htst _ (by norm_num)
  · rw [← paired_minus]
    exact htst _ (by norm_num)

theorem high_component (hz : z ≠ 0) (hθ : 0 < θ) :
    ∀ᶠ Y : ℕ in atTop, ∀ {ε δ c C : ℝ}, 0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c →
      ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell (freezeStep Y) z ε δ c C t)
        (a : UnitGridChoice q) [Fintype (Γ a.n)],
      (𝔼 ξ,highLoss (gridMap a.n) z (positions realPeriod) (unitPool (freezeStep Y) (scaleT t))
        (q.F a.n) θ ξ) ≤ 49/10 * q.density * totalMass (q.F a.n) := by
  obtain ⟨D,hD⟩ := exists_nat_gt (2000/θ)
  have h₀ : 0 < (D:ℝ) := lt_trans (by positivity) hD
  let : NeZero D := ⟨(Nat.cast_pos.mp h₀).ne'⟩
  have hD' : 2*(D:ℝ)⁻¹ ≤ θ/1000 := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ h₀ (by norm_num)]
    linarith only [(div_lt_iff₀ hθ).mp hD]
  filter_upwards [screen_tasks D hz hθ] with Y hs ε δ c C he he' hδ hc
  obtain ⟨p⟩ := choose_plan (freezeStep_pos Y) D selWalkPower
  filter_upwards [hs p (C:=C) he he' hδ hc,
    p.fixed (freezeStep_pos Y) hz hθ hD' he he' hδ hc C] with t hh hp q a inst
  exact hp q a (hh q a)

end Window
end
end Seven
end

-- SevenFinish
section
open Filter
open scoped Classical BigOperators

namespace Seven
noncomputable section
namespace Aux
open ConeSelection

def Last : Prop :=
  ∀ z : O, z ≠ 0 → ∃ E : ℝ, 0 < E ∧ ∀ᶠ Y : ℕ in atTop,
    ∀ {ε δ c C : ℝ}, 0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c → 0 < C →
    ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell (freezeStep Y) z ε δ c C t)
      (g : UnitGridChoice q), PreScreen q g E

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem represents_of_last (h : Last) (z : O) : Represents z := by
  by_cases hz : z = 0
  · rw [hz]
    exact represents_zero
  obtain ⟨E,hE,hs⟩ := h z hz
  obtain ⟨θ,hθ,_,hb⟩ := bridge_eventually E hE
  obtain ⟨Y,hY,hhi⟩ := (hs.and (Window.high_component hz hθ)).exists
  have hm := freezeStep_pos Y
  have he : 0 < (1:ℝ)/1000 := by norm_num
  obtain ⟨δ,c,C,hd,hc,hC,hshell⟩ := scaleT_unit_grid hm hz he le_rfl
  have hbridge := hb (C:=C) hm hz he le_rfl hd hc
  have hmiddle := reduce_middle hm hz he le_rfl hd hc hC
  obtain ⟨t,ht,⟨⟨q,⟨g⟩⟩,hp,hh,hb',hm'⟩⟩ := good_late
    (hshell.and ((hY he le_rfl hd hc hC).and
      ((hhi (C:=C) he le_rfl hd hc).and (hbridge.and hmiddle))))
  let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
  apply hm' ht q g
  exact (hb' ht q g (hp q g)).trans ((add_le_add (hh q g) le_rfl).trans_eq (by ring))

theorem finish (h : Last) :
    by
      classical
      exact
        let I : Ideal (Polynomial ℤ) := Ideal.span
          {Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1}
        ∀ z : Polynomial ℤ ⧸ I,
          ∃ p q : Polynomial ℤ ⧸ I, Prime p ∧ Prime q ∧ p + q = z := by
  intro I z
  exact represents_ringEquiv quotientEquiv (represents_of_last h (quotientEquiv z))

end Aux
end
end Seven
end

