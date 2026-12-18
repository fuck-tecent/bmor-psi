import Conjectures.LogRank.SzQuarter.Part21

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.ScaleTransfer.Budget
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {T q i j h m u : ℕ} {F R B : ℝ}

structure Budget (T q i j h : ℕ) (F R B : ℝ) : Prop where
  large : 10^100 ≤ T
  slack : gap ≤ F
  slack_le : F ≤ T
  op : 1 ≤ R
  op_le : R ≤ T
  rate : 0 ≤ B
  rate_le : B ≤ T
  tolerance : 1/precision B ≤ T
  factors : (q:ℝ) ≤ T
  first : log (2+(i:ℝ)) ≤ T
  second : log (2+(j:ℝ)) ≤ T
  output : log (2+(h:ℝ)) ≤ T

lemma Budget.scale (b : Budget T q i j h F R B) : 512 ≤ (T:ℝ) := by
  exact_mod_cast le_trans (by norm_num : (512:ℕ) ≤ 10^100) b.large

lemma Budget.large_real (b : Budget T q i j h F R B) : (10:ℝ)^100 ≤ T := by
  exact_mod_cast b.large

lemma Budget.product (b : Budget T q i j h F R B) {x : ℝ} (hx : 0 ≤ x) (he : x ≤ T) :
    x*R ≤ (T:ℝ)^5-1 := by
  have h2 : 2 ≤ (T:ℝ) := by linarith only [b.scale]
  have hR := Fits.small h2 (zero_le_one.trans b.op) b.op_le
  have h := (((Fits.small h2 hx he).mul hR).add (Fits.one h2)).upper
    (by decide : _ ≤ 5)
  linarith only [h]

lemma Budget.cover (b : Budget T q i j h F R B) :
    R ≤ 64*precision B*((T:ℝ)^5-1) := by
  have hp := precision_pos B
  have he := b.product (by positivity) b.tolerance
  rw [one_div,inv_mul_le_iff₀ hp] at he
  have hR := b.op
  linarith only [he,hR]

lemma spacing_pos : 0 < spacing := by norm_num [spacing]

lemma blocks_large (hT : 10^100 ≤ T) (hm : T^128 ≤ m) : T^126 ≤ m/spacing := by
  rw [Nat.le_div_iff_mul_le spacing_pos]
  have h1 : spacing ≤ T := (by norm_num [spacing] : spacing ≤ 10^100).trans hT
  have h2 : 1 ≤ T := spacing_pos.trans_le h1
  refine le_trans (Nat.mul_le_mul_left _ h1) ?_
  rw [← pow_succ]
  exact (Nat.pow_le_pow_right h2 (by decide : 126+1 ≤ 128)).trans hm

lemma blocks_upper (h : 0 < m/spacing) : (m:ℝ) ≤ 2*spacing*(m/spacing:ℕ) := by
  have h₁ := Nat.lt_div_mul_add (a := m) spacing_pos
  have h₂ : spacing ≤ m/spacing*spacing := Nat.le_mul_of_pos_left _ h
  have h₃ : m ≤ 2*spacing*(m/spacing) := by
    rw [mul_assoc,Nat.mul_comm spacing]
    omega
  exact_mod_cast h₃

lemma group_fit (g : ℕ) (hg : 1 ≤ g) (m : ℕ) :
    2*(m/spacing)*g ≤ g*m - 2*(m/spacing) := by
  let l := m/spacing
  have h : 4*l ≤ m := le_trans (Nat.mul_le_mul_right _ (by norm_num [spacing] : 4 ≤ spacing))
    (Nat.mul_div_le _ _)
  apply Nat.le_sub_of_add_le
  calc
    _ ≤ 2*l*g + 2*l*g := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hg) _
    _ = g*(4*l) := by ring
    _ ≤ g*m := Nat.mul_le_mul_left g h

lemma group_fit_second (m : ℕ) :
    2*(m/spacing)*10^60 ≤ m - 2*(m/spacing) := by
  have h := Nat.mul_div_le m spacing
  apply Nat.le_sub_of_add_le
  calc
    _ = (2*10^60+2)*(m/spacing) := by ring
    _ ≤ spacing*(m/spacing) := Nat.mul_le_mul_right _ (by norm_num [spacing])
    _ ≤ m := h

theorem Budget.read_fit (b : Budget T q i j h F R B) (hu : F^2 ≤ (2:ℝ)^u)
    (hm : T^128 ≤ m) :
    ReadFit q i j h m F ((T:ℝ)^5) R B (T^2) (T^64) (m/spacing)
      (2^u) (10^60) (2^u*m-2*(m/spacing)) (m-2*(m/spacing)) := by
  have ht : 1 ≤ T := le_trans (by norm_num : 1 ≤ (10:ℕ)^100) b.large
  have hk := blocks_large b.large hm
  have hp : 0 < m/spacing := lt_of_lt_of_le (pow_pos ht _) hk
  have hsq := b.product (gap_pos.le.trans b.slack) b.slack_le
  have hT : (T:ℝ)^2 ≤ ((T^64:ℕ):ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right ht (by decide : 2 ≤ 64)
  refine ⟨⟨b.slack,b.op,hsq,pow_pos ht _,hp,?_,?_,group_fit _ (one_le_pow₀ (by norm_num)) _,
    group_fit_second _,size_of_division b.scale hk⟩,b.rate,b.cover,
    cards_fit b.scale b.first hT,cards_fit b.scale b.second hT,
    size_of_gauge b.scale b.factors b.output le_rfl,
    size_of_gauge b.scale b.factors b.output ((Nat.pow_le_pow_right ht (by decide)).trans hk),
    Nat.div_le_self _ _,blocks_upper hp⟩
  · push_cast
    exact hu.trans (le_add_of_nonneg_right zero_le_one)
  norm_num [gap]

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Escape
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open CubePower

variable {T m u q i j h : ℕ} {F R B K D f : ℝ}

def rate (u : ℕ) (D f : ℝ) : ℝ := 10^6*(2+u:ℝ)*(D+1)/f

lemma Budget.rare_cost (b : Budget T q i j h F R B)
    (hK : 2 ≤ K) (ht : (T:ℝ)^128 ≤ K^(f/32))
    (hm : (m:ℝ) ≤ 2*K^(f/16)) :
    rarity B R m ≤ K^f / 10 := by
  have hT : 2 ≤ (T:ℝ) := by linarith only [b.scale]
  have hp : 1 ≤ (T:ℝ) := by linarith only [hT]
  have ht1 : (T:ℝ) ≤ K^(f/32) :=
    ((Fits.self hT).upper (by decide : 1 ≤ 128)).trans ht
  have ht4 : (T:ℝ)^4 ≤ K^(f/32) :=
    (pow_le_pow_right₀ hp (by decide : 4 ≤ 128)).trans ht
  have hA := Fits.small hT b.rate b.rate_le
  have hR := Fits.small hT (zero_le_one.trans b.op) b.op_le
  have hC := Fits.small hT (by norm_num : 0 ≤ (10:ℝ)^6)
    ((by norm_num : (10:ℝ)^6 ≤ 10^100).trans b.large_real)
  have he : 10^6*(B+R+1) ≤ K^(f/32) :=
    ((hC.mul ((hA.add hR).add (Fits.one hT))).upper (by decide)).trans ht4
  have hk : 0 < K := by linarith only [hK]
  let x := K^(f/32)
  have hx : 20 ≤ x := (by linarith only [b.scale] : 20 ≤ (T:ℝ)).trans ht1
  have h1 : 1 ≤ x := by linarith only [hx]
  have h2 : K^(f/16) = x^2 := by
    unfold x
    rw [← rpow_mul_natCast hk.le]
    congr 1
    push_cast
    ring
  have h3 : K^f = x^32 := by
    unfold x
    rw [← rpow_mul_natCast hk.le]
    congr 1
    push_cast
    ring
  unfold rarity
  refine (mul_le_mul he hm (by positivity) (by positivity)).trans ?_
  rw [h2,h3]
  change x*(2*x^2) ≤ x^32/10
  have hh : 20 ≤ x^29 :=
    hx.trans ((pow_one _).symm.le.trans (pow_le_pow_right₀ h1 (by decide)))
  linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg (zero_le_one.trans h1) 3)]

variable {H G I J X : Type} [Fintype H] [Fintype G] [Fintype I] [Fintype J]
  [Fintype X] {μ : Law X} {p : X → H → ℝ} {y : X → G → ℝ}
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {C : Matrix (∀ i, W i) (H × G) ℝ} {Q : Set (G → ℝ)}

theorem division_escape (hK : 2 ≤ K) (hD : 1 ≤ D) (hf : 0 < f)
    (hu : F^2 ≤ (2:ℝ)^u)
    (ht : (T:ℝ)^128 ≤ K^(f/32))
    (hdim : (Fintype.card H:ℝ) * Fintype.card G ≤ K^(100*(D+1)))
    (b : Budget T (Fintype.card J) (Fintype.card I) (Fintype.card Y.J) (Fintype.card N.J)
      F R (rate u D f))
    (hm : MapBounds A Y C R) (hN : ∀ j, Bound (N.B j) R)
    (ha : ∀ x, 0 < μ x → Scored N A Y C F Q (p x) (y x)) :
    exp (-(K^f/10)) < failure μ N C (precision (rate u D f)) p y := by
  let a : Signal μ H := ⟨p,fun x hx => by rw [← vnorm_sq,(ha x hx).left,one_pow]⟩
  let d : Signal μ G := ⟨y,fun x hx => by rw [← vnorm_sq,(ha x hx).right,one_pow]⟩
  obtain ⟨j,hj⟩ := Comparison.power_two_block a d u hK hD hf hdim
  let m : ℕ := 2^j
  obtain ⟨hlo,hhi,hinfo⟩ := hj
  have hl : T^128 ≤ m := by exact_mod_cast ht.trans hlo
  have hs := b.read_fit hu hl
  have h1 : 1 ≤ (T:ℝ) := by linarith only [b.scale]
  have hn : ∀ j, Bound (N.B j) ((T:ℝ)^5 - 1) := by
    intro j v
    refine (hN j v).trans (mul_le_mul_of_nonneg_right ?_ (vnorm_nn _))
    exact (one_mul R).symm.le.trans (b.product zero_le_one h1)
  by_contra! hfail
  have he := b.rare_cost hK ht hhi
  have h' := forced_information (a := a) (d := d) hs hm hn ha
    (hfail.trans (exp_le_exp.mpr (neg_le_neg he)))
  have hm' : spacing*(m/spacing) ≤ m := Nat.mul_div_le _ _
  have h2 : 2*(m/spacing) ≤ m :=
    (Nat.mul_le_mul_right _ (by norm_num [spacing] : 2 ≤ spacing)).trans hm'
  have h3 : 2*(m/spacing) ≤ 2^u*m :=
    h2.trans (Nat.le_mul_of_pos_left m (by positivity))
  rw [Nat.sub_add_cancel h3,Nat.sub_add_cancel h2] at h'
  exact h'.not_ge hinfo

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Extended
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {C : Matrix (∀ i, W i) (H × G) ℝ}
  {p : H → ℝ} {y : G → ℝ} {F R δ : ℝ} {B : Mat G}

abbrev Extended (G : Type) := G ⊕ (G ⊕ Unit)

def triple (x y : G → ℝ) (t : ℝ) : Extended G → ℝ :=
  Sum.elim x (Sum.elim y (fun _ => t))

def firstRead (G : Type) : Matrix G (Extended G) ℝ := pullM Sum.inl

def secondRead (G : Type) : Matrix G (Extended G) ℝ := pullM (fun i => Sum.inr (Sum.inl i))

lemma firstRead_apply (x y : G → ℝ) (t : ℝ) : firstRead G *ᵥ triple x y t = x := by
  rw [firstRead,pullM_mul]
  rfl

lemma secondRead_apply (x y : G → ℝ) (t : ℝ) : secondRead G *ᵥ triple x y t = y := by
  rw [secondRead,pullM_mul]
  rfl

lemma triple_dot (v : Extended G → ℝ) (x y : G → ℝ) (t : ℝ) :
    v ⬝ᵥ triple x y t = (firstRead G *ᵥ v) ⬝ᵥ x + (secondRead G *ᵥ v) ⬝ᵥ y +
      v (.inr (.inr ())) * t := by
  rw [firstRead,secondRead,pullM_mul,pullM_mul,add_assoc]
  simp [dotProduct,Fintype.sum_sum_type,triple]

lemma triple_norm (x y : G → ℝ) (t : ℝ) :
    vnorm (triple x y t)^2 = vnorm x^2 + vnorm y^2 + t^2 := by
  rw [vnorm_sq,triple_dot,firstRead_apply,secondRead_apply,vnorm_sq,vnorm_sq,sq]
  rfl

lemma firstRead_small (G : Type) [Fintype G] : Small (firstRead G) := by
  intro v
  rw [firstRead,pullM_mul]
  conv_rhs => rw [dotProduct,Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (dot_nn (v ∘ Sum.inr))

def extGraph (B : Mat G) : Set (Extended G → ℝ) :=
  {x | secondRead G *ᵥ x = B *ᵥ (firstRead G *ᵥ x)}

def point (B : Mat G) (y : G → ℝ) : Extended G → ℝ :=
  (1/2:ℝ) • triple y (B *ᵥ y) (√(4-vnorm y^2-vnorm (B *ᵥ y)^2))

lemma point_first (B : Mat G) (y : G → ℝ) : firstRead G *ᵥ point B y = (1/2:ℝ) • y := by
  rw [point,mulVec_smul,firstRead_apply]

lemma point_member (B : Mat G) (y : G → ℝ) : point B y ∈ extGraph B := by
  change secondRead G *ᵥ point B y = _
  rw [point_first,point,mulVec_smul,secondRead_apply,mulVec_smul]

lemma point_unit (hy : vnorm y ≤ 1) (hb : vnorm (B *ᵥ y) ≤ 1) :
    vnorm (point B y) = 1 := by
  have he : 0 ≤ 4-vnorm y^2-vnorm (B *ᵥ y)^2 := by
    nlinarith only [hy,hb,vnorm_nn y,vnorm_nn (B *ᵥ y)]
  have hh : vnorm (point B y)^2 = 1 := by
    rw [point,vnorm_scale,mul_pow,sq_abs,triple_norm,sq_sqrt he]
    ring
  nlinarith only [hh,vnorm_nn (point B y)]

def moreGauge (Y : Gauge G) : Gauge (Extended G) where
  J := Y.J
  E := Y.E
  B j := Y.B j * firstRead G

def moreC (C : Matrix (∀ i, W i) (H × G) ℝ) :
    Matrix (∀ i, W i) (H × Extended G) ℝ :=
  C * ((1 : Mat H) ⊗ₖ firstRead G)

omit [Fintype J] [∀ j, Fintype (W j)] in
lemma moreC_prod (C : Matrix (∀ i, W i) (H × G) ℝ) (x : H → ℝ) (v : Extended G → ℝ) :
    moreC C *ᵥ prodVec x v = C *ᵥ prodVec x (firstRead G *ᵥ v) := by
  rw [moreC,← mulVec_mulVec,kron_prod,one_mulVec]

omit [Fintype J] [∀ j, Fintype (W j)] in
lemma moreC_point (C : Matrix (∀ i, W i) (H × G) ℝ)
    (B : Mat G) (x : H → ℝ) (y : G → ℝ) :
    moreC C *ᵥ prodVec x (point B y) = (1/2:ℝ) • (C *ᵥ prodVec x y) := by
  rw [moreC_prod,point_first,← mulVec_smul]
  congr 1
  simpa only [one_smul,one_mul] using prodVec_scale 1 (1/2) x y

lemma Pass.point (B : Mat G) (h : Pass N C δ p y) (hd : 0 ≤ δ) :
    Pass N (moreC C) δ p (point B y) := by
  rw [Pass,moreC_point,lift_smul]
  refine (Tests.scale h _).mono ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  linarith

lemma adm_project {v : Extended G → ℝ} (h : (moreGauge Y).adm v) :
    Y.adm (firstRead G *ᵥ v) := by
  refine ⟨(sqrt_le_sqrt (firstRead_small G v)).trans h.1,fun j => ?_⟩
  rw [mulVec_mulVec]
  exact h.2 j

lemma point_adm (hy : Y.adm y) (hb : vnorm (B *ᵥ y) ≤ 1) :
    (moreGauge Y).adm (point B y) := by
  refine ⟨(point_unit hy.1 hb).le,fun j => ?_⟩
  change Y.J at j
  change vnorm ((Y.B j * firstRead G) *ᵥ point B y) ≤ 1
  rw [← mulVec_mulVec,point_first,mulVec_smul,vnorm_scale,abs_of_pos (by norm_num)]
  linarith only [hy.2 j]

lemma MapBounds.more (hR : 0 ≤ R) (h : MapBounds A Y C R) :
    MapBounds A (moreGauge Y) (moreC C) R := by
  refine ⟨h.first,fun j v => ?_,fun v => ?_⟩
  · change Y.J at j
    change vnorm ((Y.B j * firstRead G) *ᵥ v) ≤ _
    rw [← mulVec_mulVec]
    exact (h.second j _).trans (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (firstRead_small G v)) hR)
  rw [moreC,← mulVec_mulVec]
  have h1 : Small (1 : Mat H) := fun v => by rw [one_mulVec]
  exact (h.output _).trans (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (small_kron h1 (firstRead_small G) v)) hR)

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Chosen
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {C : Matrix (∀ i, W i) (H × G) ℝ} {w : ∀ j, W j → ℝ}
  {p : H → ℝ} {y : G → ℝ} {F R r : ℝ} {B : Mat G} {n : ℕ}

lemma more_target (C : Matrix (∀ i, W i) (H × G) ℝ)
    (w : ∀ j, W j → ℝ) (r : ℝ) (x : H → ℝ) (v : Extended G → ℝ) :
    prodVec x v ⬝ᵥ target (moreC C) w r =
      prodVec x (firstRead G *ᵥ v) ⬝ᵥ target C w r := by
  rw [target_dot,target_dot,moreC_prod]

lemma Cap.more (h : Cap N A Y F (target C w r)) :
    Cap N A (moreGauge Y) F (target (moreC C) w r) := by
  intro x v hx ht hv
  rw [more_target]
  exact h x _ hx ht (adm_project hv)

def priceSource (B : Mat G) (z b : G → ℝ) : Extended G → ℝ :=
  triple (z - Bᵀ *ᵥ b) b 0

lemma priceSource_norm {z b : G → ℝ}
    (hz : vnorm (z - Bᵀ *ᵥ b) ≤ 1) (hb : vnorm b ≤ 1) :
    vnorm (priceSource B z b) ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [priceSource,triple_norm]
  nlinarith only [hz,hb,vnorm_nn b,vnorm_nn (z - Bᵀ *ᵥ b)]

lemma priceSource_dot {v : Extended G → ℝ} (hv : v ∈ extGraph B)
    (z b : G → ℝ) :
    v ⬝ᵥ priceSource B z b = (firstRead G *ᵥ v) ⬝ᵥ z := by
  change secondRead G *ᵥ v = B *ᵥ (firstRead G *ᵥ v) at hv
  rw [priceSource,triple_dot,hv,dotProduct_sub,mul_zero,add_zero,dotProduct_comm (B *ᵥ _),
    mv_dot,transpose_transpose,dotProduct_comm b,sub_add_cancel]

lemma score_graph {u q : G → ℝ} {c : ℝ}
    (hu : vnorm u ≤ 2) (hq : vnorm q = 1)
    (hc : 1/3 ≤ c) (he : q ⬝ᵥ u = c) :
    vnorm (c⁻¹ • u - q) ≤ 100 ∧ q ⬝ᵥ (c⁻¹ • u - q) = 0 := by
  constructor
  · refine (vnorm_sub _ _).trans ?_
    rw [vnorm_scale,hq]
    linarith only [mul_le_mul (inv_score hc).2 hu (vnorm_nn _) (by norm_num)]
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,he,← vnorm_sq,hq,
    inv_mul_cancel₀ (inv_score hc).1.ne',one_pow,sub_self]

structure Chosen (N : Gauge (∀ i, W i)) (A : I → Matrix (∀ i, W i) H ℝ)
    (Y : Gauge G) (C : Matrix (∀ i, W i) (H × G) ℝ) (F : ℝ)
    (p : H → ℝ) (y : G → ℝ) : Prop where
  left : vnorm p = 1
  tests : firstTests N A p (1/F)
  adm : Y.adm y
  witness : ∃ w r, N.adm (product w) ∧ 0 ≤ r ∧ r ≤ 1 ∧
    2/3 ≤ prodVec p y ⬝ᵥ target C w r ∧ Cap N A Y F (target C w r) ∧
    ∀ v, Y.adm v → |prodVec p v ⬝ᵥ target C w r| ≤ 1

theorem Chosen.score (hR : 1 ≤ R) (hm : MapBounds A Y C R)
    (hn : 4*R^2 ≤ (n:ℝ)) (a : Chosen N A Y C F p y) :
    ∃ t : Fin n → Option Y.J, Scored N A (moreGauge Y) (moreC C) F
      (extGraph (priceMap Y t)) p (point (priceMap Y t) y) := by
  obtain ⟨w,r,hw,hr,hr',hs,hcap,hfixed⟩ := a.witness
  let z := slice p (target C w r)
  have hz : vnorm z ≤ R := (slice_bound a.left _).trans
    (target_bound (zero_le_one.trans hR) hm.output hr hr' hw)
  have hz' : ∀ v, Y.adm v → |v ⬝ᵥ z| ≤ 1 := fun v hv => by
    rw [show z = _ from rfl,← slice_dot]
    exact hfixed v hv
  obtain ⟨t,b,hb,hb'⟩ := choose_price hR hm.second hz' hz hn
  have hn' : 0 < (n:ℝ) := by nlinarith only [hR,hn]
  let B := priceMap Y t
  have hB := priceMap_unit t hn' a.adm
  have hq := point_unit a.adm.1 hB
  let c := (1/2:ℝ)*(y ⬝ᵥ z)
  rw [slice_dot] at hs
  have hc : 1/3 ≤ c := by unfold c z; linarith only [hs]
  let u := priceSource B z b
  have he : point B y ⬝ᵥ u = c := by
    rw [show u = _ from rfl,priceSource_dot (point_member B y),point_first,
      smul_dotProduct,smul_eq_mul]
  obtain ⟨hd,ho⟩ := score_graph (priceSource_norm hb' hb) hq hc he
  refine ⟨t,a.left,hq,point_member _ _,a.tests,point_adm a.adm hB,w,r,c,_,hw,hr,hr',hc,
    hd,ho,hcap.more,?_⟩
  intro v hv
  rw [Graph,dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_add_cancel,priceSource_dot hv,
    ← slice_dot p v,more_target,slice_dot]

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Common
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X I : Type} [Fintype X] [Fintype I] {μ ν : Law X} {a : ℝ}

lemma Change.mean (h : Change μ ν a) {g : X → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ν.E g ≤ exp a * μ.E g := by
  simp only [Law.E,mul_sum,← mul_assoc]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x) (hg _)

lemma common_event {P : I → X → Prop} (h : ∀ x, 0 < μ x → ∃ i, P i x) :
    ∃ (i : I) (ν : Law X), Change μ ν (log (Fintype.card I)) ∧
      ∀ x, 0 < ν x → P i x := by
  obtain ⟨x,hx⟩ := μ.exists_pos
  obtain ⟨j,_⟩ := h x hx
  have hI : Nonempty I := ⟨j⟩
  have hcard : 0 < (Fintype.card I:ℝ) := by positivity
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset I) (fun i => μ.prob (P i)) univ_nonempty
  have hs : 1 ≤ ∑ j, μ.prob (P j) := by
    rw [show (∑ j, μ.prob (P j)) = μ.E (fun y => ∑ j, if P j y then 1 else 0) by
      simp only [Law.prob_E,Law.E,mul_sum]
      rw [sum_comm]]
    refine μ.le_E_of_forall_le fun y hy => ?_
    obtain ⟨l,hl⟩ := h y hy
    exact (ite_eq_left hl : (if P l y then (1:ℝ) else 0) = 1).symm.le.trans
      (single_le_sum (f := fun j => if P j y then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) (mem_univ l))
  have ht : 1 ≤ (Fintype.card I:ℝ)*μ.prob (P i) := by
    simpa using hs.trans (sum_le_sum hi)
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le ht) hcard.le
  refine ⟨i,μ.condition (P i),(change_condition _ hp).mono ?_,fun y hy =>
    ((μ.condition_pos_iff _ hp y).mp hy).2⟩
  rwa [← exp_le_exp,exp_neg,exp_log hp,exp_log hcard,inv_le_iff_one_le_mul₀ hp]

namespace Coord

variable {H G J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {C : Matrix (∀ i, W i) (H × G) ℝ} {p : X → H → ℝ} {y : X → G → ℝ} {δ : ℝ}

lemma failure_bound (B : Mat G) (h : Change μ ν a) (hd : 0 ≤ δ) :
    failure ν N (moreC C) δ p (fun x => point B (y x)) ≤ exp (2*a)*failure μ N C δ p y := by
  let g := fun i => μ.prob (fun x => ¬Pass N C δ (p x) (y i))
  have hg : ∀ i, 0 ≤ g i := fun i => μ.prob_nn _
  calc
    _ ≤ ν.E (fun i => exp a * g i) := ν.E_mono fun i _ =>
      (ν.prob_mono fun x hx => fun he => hx (Pass.point B he hd)).trans (h.prob _)
    _ ≤ exp a * (exp a * μ.E g) := by
      rw [Law.E_mul_left]
      exact mul_le_mul_of_nonneg_left (h.mean hg) (exp_pos _).le
    _ = _ := by rw [two_mul,exp_add,mul_assoc]; rfl

end Coord

end LogRank.ScaleTransfer
end

-- LogRank.ScaleTransfer.Selected
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {T u q i h : ℕ} {F R B K D f : ℝ}
  {H G I J X : Type} [Fintype H] [Fintype G] [Fintype I] [Fintype J]
  [Fintype X] {μ : Law X} {p : X → H → ℝ} {y : X → G → ℝ}
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {C : Matrix (∀ i, W i) (H × G) ℝ}

omit [Fintype G] in
lemma Budget.price_cost (b : Budget T q i (Fintype.card Y.J) h F R B)
    (hK : 2 ≤ K) (hf : 0 < f) (ht : (T:ℝ)^128 ≤ K^(f/32)) :
    10*log (Fintype.card (Fin ⌈4*R^2⌉₊ → Option Y.J)) ≤ K^f := by
  have h₂ : 2 ≤ (T:ℝ) := by linarith only [b.scale]
  have h₁ : 1 ≤ K := by linarith only [hK]
  have hR := Fits.small h₂ (zero_le_one.trans b.op) b.op_le
  have h₄ := Fits.small h₂ (by norm_num : (0:ℝ)≤4) (by linarith only [b.scale])
  have h₁₀ := Fits.small h₂ (by norm_num : (0:ℝ)≤10) (by linarith only [b.scale])
  have hj : Fits (T:ℝ) (log ((Fintype.card Y.J:ℝ)+1)) 1 := Fits.small h₂
    (log_nonneg (by simp))
    ((log_le_log (by positivity) (by linarith : (Fintype.card Y.J:ℝ)+1 ≤
      2+Fintype.card Y.J)).trans b.second)
  rw [Fintype.card_fun,Fintype.card_option,Fintype.card_fin]
  push_cast
  rw [log_pow]
  exact ((h₁₀.mul (((h₄.mul (hR.pow 2)).ceil).mul hj)).upper (by decide)).trans
    (ht.trans (rpow_le_rpow_of_exponent_le h₁ (by linarith)))

lemma extended_size (hK : 2 ≤ K) (hD : 1 ≤ D)
    (hH : (Fintype.card H:ℝ) ≤ K^(10*(D+1)))
    (hG : (Fintype.card G:ℝ) ≤ K^(10*(D+1))) :
    (Fintype.card H:ℝ) * Fintype.card (Extended G) ≤ K^(100*(D+1)) := by
  have hk : 0 < K := by linarith
  have h₁ : 1 ≤ K := by linarith
  have hh : 1 ≤ K^(10*(D+1)) := one_le_rpow h₁ (by linarith)
  have hg : (Fintype.card (Extended G):ℝ) ≤ K^(10*(D+1))*K^2 := by
    simp only [Extended,Fintype.card_sum,Fintype.card_unit,Nat.cast_add,Nat.cast_one]
    have hk' : 4 ≤ K^2 := by nlinarith
    linarith only [hG,hh,mul_le_mul_of_nonneg_left hk' (zero_le_one.trans hh)]
  refine (mul_le_mul hH hg (by positivity) (by positivity)).trans ?_
  rw [← mul_assoc,← rpow_add hk,← Real.rpow_two K,← Real.rpow_add hk]
  exact rpow_le_rpow_of_exponent_le h₁ (by linarith)

theorem selected_escape (hK : 2 ≤ K) (hD : 1 ≤ D) (hf : 0 < f)
    (hu : F^2 ≤ (2:ℝ)^u)
    (ht : (T:ℝ)^128 ≤ K^(f/32))
    (hH : (Fintype.card H:ℝ) ≤ K^(10*(D+1)))
    (hG : (Fintype.card G:ℝ) ≤ K^(10*(D+1)))
    (b : Budget T (Fintype.card J) (Fintype.card I) (Fintype.card Y.J) (Fintype.card N.J)
      F R (rate u D f))
    (hm : MapBounds A Y C R) (hN : ∀ j, Bound (N.B j) R)
    (ha : ∀ x, 0 < μ x → Chosen N A Y C F (p x) (y x)) :
    exp (-(K^f/2)) < failure μ N C (precision (rate u D f)) p y := by
  let n := ⌈4*R^2⌉₊
  let P := fun (t : Fin n → Option Y.J) x =>
    Scored N A (moreGauge Y) (moreC C) F (extGraph (priceMap Y t)) (p x)
      (point (priceMap Y t) (y x))
  obtain ⟨t,ν,hν,hs⟩ := common_event (μ := μ) (P := P)
    (fun x hx => Chosen.score b.op hm (Nat.le_ceil _) (ha x hx))
  have he := division_escape hK hD hf hu ht (extended_size hK hD hH hG) b
    (hm.more (zero_le_one.trans b.op)) hN (μ := ν) (p := p)
    (y := fun x => point (priceMap Y t) (y x)) hs
  have hh := he.trans_le (failure_bound (priceMap Y t) hν (precision_pos _).le)
  have hp := b.price_cost (Y := Y) hK hf ht
  by_contra! hfail
  have hh' := hh.trans_le (mul_le_mul_of_nonneg_left hfail (exp_pos _).le)
  rw [← exp_add,exp_lt_exp] at hh'
  have hk : 0 < K := by linarith only [hK]
  unfold n at hh'
  linarith only [hh',hp,rpow_pos_of_pos hk f]

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Counts
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I J : Type} [Fintype I] [Fintype J] {T : ℝ} {m n : ℕ}

def logCard (I : Type) [Fintype I] := log (2+(Fintype.card I:ℝ))

lemma logCard_nn (I : Type) [Fintype I] : 0 ≤ logCard I :=
  log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card I)])

lemma logCard_sum (I J : Type) [Fintype I] [Fintype J] :
    logCard (I ⊕ J) ≤ logCard I + logCard J := by
  simp only [logCard,Fintype.card_sum,Nat.cast_add]
  rw [← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  nlinarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card I),
    Nat.cast_nonneg (α := ℝ) (Fintype.card J)]

lemma logCard_prod (I J : Type) [Fintype I] [Fintype J] :
    logCard (I × J) ≤ logCard I + logCard J := by
  simp only [logCard,Fintype.card_prod,Nat.cast_mul]
  rw [← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card I),
    Nat.cast_nonneg (α := ℝ) (Fintype.card J)]

lemma logCard_fun (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] :
    logCard (I → J) ≤ 3 + (Fintype.card I:ℝ) * logCard J := by
  simp only [logCard,Fintype.card_fun,Nat.cast_pow]
  have hi : 1 ≤ (2+(Fintype.card J:ℝ))^Fintype.card I :=
    one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card J)])
  have hj := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (Fintype.card J))
    (by linarith : (Fintype.card J:ℝ) ≤ 2+Fintype.card J) (Fintype.card I)
  have he : 2 + (Fintype.card J:ℝ)^Fintype.card I ≤
      3*(2+(Fintype.card J:ℝ))^Fintype.card I := by linarith only [hi,hj]
  refine (log_le_log (by positivity) he).trans ?_
  rw [log_mul (by norm_num) (by positivity),log_pow]
  exact add_le_add_left (log_le_self (by norm_num)) _

lemma logCard_option (I : Type) [Fintype I] : logCard (Option I) ≤ logCard I + 2 := by
  simp only [logCard,Fintype.card_option,Nat.cast_add,Nat.cast_one]
  have h : 2+((Fintype.card I:ℝ)+1) ≤ (2+(Fintype.card I:ℝ))*2 := by
    linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  refine (log_le_log (by positivity) h).trans ?_
  rw [log_mul (by positivity) (by norm_num)]
  exact add_le_add_right (log_le_self (by norm_num)) _

lemma logCard_le (I : Type) [Fintype I] : logCard I ≤ 2+Fintype.card I :=
  log_le_self (by positivity)

lemma card_log {I : Type} [Fintype I] [Nonempty I] :
    log (Fintype.card I) ≤ logCard I := by
  exact log_le_log (by positivity) (by linarith)

namespace Fits

lemma tiny (h : 4 ≤ T) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 4) : Fits T x 1 :=
  small (by linarith only [h]) hx (hx'.trans h)

lemma sumType (h : Fits T (logCard I) n) (k : Fits T (logCard J) m) :
    Fits T (logCard (I ⊕ J)) (max n m + 1) :=
  (h.add k).lower (logCard_nn _) (logCard_sum I J)

lemma prodType (h : Fits T (logCard I) n) (k : Fits T (logCard J) m) :
    Fits T (logCard (I × J)) (max n m + 1) :=
  (h.add k).lower (logCard_nn _) (logCard_prod I J)

lemma funType [DecidableEq I] (h : Fits T (Fintype.card I) n) (k : Fits T (logCard J) m)
    (hT : 4 ≤ T) : Fits T (logCard (I → J)) (max 1 (n+m) + 1) :=
  ((tiny hT (by norm_num : (0:ℝ)≤3) (by norm_num)).add (h.mul k)).lower
    (logCard_nn _) (logCard_fun I J)

lemma finType (h : Fits T n m) : Fits T (logCard (Fin n)) (max 1 m + 1) :=
  ((small h.base (by norm_num : (0:ℝ)≤2) h.base).add h).lower
    (logCard_nn _) (by simpa using logCard_le (Fin n))

lemma finFun (h : Fits T n m) {k : ℕ} (g : Fits T (logCard J) k)
    (hT : 4 ≤ T) : Fits T (logCard (Fin n → J)) (max 1 (m+k) + 1) :=
  ((tiny hT (by norm_num : (0:ℝ)≤3) (by norm_num)).add (h.mul g)).lower
    (logCard_nn _) (by simpa only [Fintype.card_fin] using logCard_fun (Fin n) J)

lemma optType (h : Fits T (logCard I) n) : Fits T (logCard (Option I)) (max n 1 + 1) :=
  (h.add (small h.base (by norm_num : (0:ℝ)≤2) h.base)).lower
    (logCard_nn _) (logCard_option I)

lemma boolean (h : 4 ≤ T) : Fits T (logCard Bool) 1 :=
  tiny h (logCard_nn _) ((logCard_le _).trans (by norm_num))

lemma unitType (h : 4 ≤ T) : Fits T (logCard Unit) 1 :=
  tiny h (logCard_nn _) ((logCard_le _).trans (by norm_num))

end Fits

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Projection
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {G : Type} [Fintype G] {Y : Gauge G} {x y z : G → ℝ} {r s : ℝ}

lemma continuous_vnorm : Continuous (vnorm (V := G)) := by
  unfold vnorm dotProduct
  fun_prop

lemma coord_vnorm (x : G → ℝ) (i : G) : ‖x i‖ ≤ vnorm x := by
  simpa only [cnorm_lift,lift,Complex.norm_real] using cnorm_coord (lift x) i

lemma compact_vball (G : Type) [Fintype G] (hr : 0 ≤ r) :
    IsCompact {x : G → ℝ | vnorm x ≤ r} := by
  apply (isCompact_closedBall (0 : G → ℝ) r).of_isClosed_subset
    (isClosed_le continuous_vnorm continuous_const)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg hr).mpr fun i => (coord_vnorm _ i).trans hx

lemma vnorm_mix (hr : 0 ≤ r) (hs : 0 ≤ s) (hx : vnorm x ≤ 1) (hy : vnorm y ≤ 1) :
    vnorm (r • x + s • y) ≤ r+s := by
  refine (vnorm_add _ _).trans ?_
  rw [vnorm_scale,vnorm_scale,abs_of_nonneg hr,abs_of_nonneg hs]
  exact add_le_add (mul_le_of_le_one_right hr hx) (mul_le_of_le_one_right hs hy)

lemma compact_adm (Y : Gauge G) : IsCompact {x | Y.adm x} := by
  have he : {x | Y.adm x} = {x | vnorm x ≤ 1} ∩
      ⋂ j, {x | vnorm (Y.B j *ᵥ x) ≤ 1} := by
    ext
    simp [Gauge.adm]
  rw [he]
  refine (compact_vball _ zero_le_one).inter_right (isClosed_iInter fun j =>
    isClosed_le (continuous_vnorm.comp ?_) continuous_const)
  unfold mulVec dotProduct
  fun_prop

lemma convex_adm (Y : Gauge G) : Convex ℝ {x | Y.adm x} := by
  intro x hx y hy a b ha hb he
  refine ⟨(vnorm_mix ha hb hx.1 hy.1).trans_eq he,fun j => ?_⟩
  rw [mulVec_add,mulVec_smul,mulVec_smul]
  exact (vnorm_mix ha hb (hx.2 j) (hy.2 j)).trans_eq he

lemma zero_adm (Y : Gauge G) : Y.adm 0 := by
  rw [adm_iff,value_zero]
  exact zero_le_one

lemma minimizer_inner {D : Set (G → ℝ)} (hD : Convex ℝ D)
    (hx : x ∈ D) (hy : y ∈ D)
    (h : ∀ u ∈ D, vnorm (z-x)^2 ≤ vnorm (z-u)^2) :
    (z-x) ⬝ᵥ (y-x) ≤ 0 := by
  by_contra! hp
  let e := (z-x) ⬝ᵥ (y-x)
  let t := e/(vnorm (y-x)^2+e)
  have he : 0 < e := hp
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
  have hh := h _ (hD hx hy (sub_nonneg.mpr ht') ht.le (sub_add_cancel _ _))
  rw [show z - ((1-t) • x + t • y) = (z-x) - t • (y-x) by module,
    vnorm_sub_sq (z-x),dotProduct_smul,smul_eq_mul,vnorm_scale,abs_of_pos ht] at hh
  have ht'' : t*(vnorm (y-x)^2+e) = e := div_mul_cancel₀ _ (by positivity)
  have hte : t*vnorm (y-x)^2 < e := by nlinarith only [ht'',ht,he]
  have hf := mul_lt_mul_of_pos_left hte ht
  unfold e at hf
  nlinarith only [hf,hh,mul_pos ht hp]

lemma projection_exists (Y : Gauge G) (z : G → ℝ) :
    ∃ x, Y.adm x ∧ ∀ u, Y.adm u → (z-x) ⬝ᵥ (u-x) ≤ 0 := by
  obtain ⟨x,hx,h⟩ := (compact_adm Y).exists_isMinOn ⟨_,zero_adm Y⟩
    (f := fun u => vnorm (z-u)^2)
    (by
      apply Continuous.continuousOn
      apply Continuous.pow
      exact continuous_vnorm.comp (show Continuous (fun u : G → ℝ => z-u) from continuous_const.sub continuous_id))
  exact ⟨x,hx,fun u hu => minimizer_inner (convex_adm Y) hx hu (fun _ hh => h hh)⟩

def project (Y : Gauge G) (z : G → ℝ) := (projection_exists Y z).choose

lemma project_adm (Y : Gauge G) (z : G → ℝ) : Y.adm (project Y z) :=
  (projection_exists Y z).choose_spec.1

lemma project_inner (z : G → ℝ) (hy : Y.adm y) :
    (z-project Y z) ⬝ᵥ (y-project Y z) ≤ 0 :=
  (projection_exists Y z).choose_spec.2 y hy

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Signed
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {G : Type} [Fintype G] {Y : Gauge G} {x y z : G → ℝ}
  {s t : ℕ} {η : ℝ}

def excess (Y : Gauge G) (y z : G → ℝ) :=
  vnorm (z-y)^2 - vnorm (z-project Y z)^2

lemma excess_nn (hy : Y.adm y) (z : G → ℝ) : 0 ≤ excess Y y z := by
  have he := project_inner z hy
  have hs := sq_nonneg (vnorm (y-project Y z))
  unfold excess
  rw [show z-y = (z-project Y z) - (y-project Y z) by abel,
    vnorm_sub_sq (z-project Y z)]
  linarith only [hs,he]

lemma excess_zero (hy : Y.adm y) : excess Y y 0 ≤ 1 := by
  have hh := pow_le_pow_left₀ (vnorm_nn _) hy.1 2
  unfold excess
  rw [vnorm_sub_sq,vnorm_zero,zero_dotProduct]
  linarith only [hh,sq_nonneg (vnorm (0-project Y 0))]

lemma excess_add (Y : Gauge G) (y z u : G → ℝ) :
    excess Y y (z+u) ≤ excess Y y z + vnorm u^2 - 2*((y-project Y z) ⬝ᵥ u) := by
  let v := project Y (z+u)-project Y z
  have he : (z-project Y z) ⬝ᵥ v ≤ 0 := project_inner z (project_adm Y (z+u))
  have eq : z+u-project Y (z+u) = (z-project Y z)+(u-v) := by unfold v; abel
  rw [excess,excess,eq,show z+u-y = (z-y)+u by abel,vnorm_add_sq,vnorm_add_sq,
    dotProduct_sub,sub_dotProduct,sub_dotProduct _ _ u,sub_dotProduct _ _ u]
  linarith only [he,sq_nonneg (vnorm (u-v))]

def signR (b : Bool) : ℝ := if b then 1 else -1

lemma sign_abs (b : Bool) : |signR b| = 1 := by cases b <;> norm_num [signR]

lemma signed_step (hη : 0 < η) (hy : Y.adm y) (hx : vnorm x ≤ 1) (z : G → ℝ) :
    ∃ b, excess Y y (z+signR b • η • x) ≤ excess Y y z + η^2 -
      η * ((y-project Y z) ⬝ᵥ x)^2 := by
  let a := (y-project Y z) ⬝ᵥ x
  have ha : |a| ≤ 2 := (dot_bound _ _).trans
    ((mul_le_of_le_one_right (vnorm_nn _) hx).trans ((vnorm_sub _ _).trans
      (by linarith only [hy.1,(project_adm Y z).1])))
  obtain ⟨b,hb⟩ : ∃ b, signR b * a = |a| := by
    rcases le_total 0 a with h|h
    · exact ⟨true,by simp [signR,abs_of_nonneg h]⟩
    exact ⟨false,by simp [signR,abs_of_nonpos h]⟩
  refine ⟨b,(excess_add Y y z _).trans ?_⟩
  rw [vnorm_scale,sign_abs,one_mul,vnorm_scale,abs_of_pos hη,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  have hv := pow_le_pow_left₀ (mul_nonneg hη.le (vnorm_nn _))
    (mul_le_of_le_one_right hη.le hx) 2
  have hd : a^2 ≤ 2*(signR b * a) := by
    rw [hb,← sq_abs]
    nlinarith only [ha,abs_nonneg a]
  unfold a at hd
  linarith only [hv,mul_le_mul_of_nonneg_left hd hη.le]

abbrev Directions (G : Type) [Fintype G] (t : ℕ) :=
  {F : Fin t → G → ℝ // ∀ i, vnorm (F i) ≤ 1}

abbrev Signs (t : ℕ) := Fin t → Bool

def signedSum (F : Directions G t) (a : Signs t) := ∑ i, signR (a i) • F.val i

def direction (Y : Gauge G) (F : Directions G t) (a : Signs t) :=
  project Y (signedSum F a)

lemma direction_adm (Y : Gauge G) (F : Directions G t) (a : Signs t) :
    Y.adm (direction Y F a) := project_adm _ _

def prepend (F : Directions G t) (x : G → ℝ) (hx : vnorm x ≤ 1) :
    Directions G (t+1) :=
  ⟨Fin.cons x F.val, fun i => Fin.cases hx (fun j => F.property j) i⟩

lemma signedSum_cons (F : Directions G t) (a : Signs t) (b : Bool)
    (hx : vnorm x ≤ 1) :
    signedSum (prepend F x hx) (Fin.cons b a) = signedSum F a + signR b • x := by
  rw [signedSum,Fin.sum_univ_succ,add_comm]
  simp [prepend,signedSum]

lemma signedSum_norm (F : Directions G t) (a : Signs t) :
    vnorm (signedSum F a) ≤ t := by
  apply real_dual_bound (by positivity)
  intro u hu
  rw [signedSum,dotProduct_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin t, (1:ℝ) := sum_le_sum fun i _ => by
      rw [dotProduct_smul,smul_eq_mul,abs_mul,sign_abs,one_mul]
      exact (dot_bound _ _).trans ((mul_le_of_le_one_left (vnorm_nn _) hu).trans (F.property _))
    _ = _ := by simp

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Canonical
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {G : Type} [Fintype G] {Y : Gauge G} {s t : ℕ} {η : ℝ}
  {y u : Fin s → G → ℝ}

def LowError (y u : Fin s → G → ℝ) (η : ℝ) : Prop :=
  ∀ x, vnorm x ≤ 1 →
    ∑ l, ((y l-u l) ⬝ᵥ x)^2 ≤ (s:ℝ)*(2*η)

lemma LowError.full (h : LowError y u η) (x : G → ℝ) :
    ∑ l, ((y l-u l) ⬝ᵥ x)^2 ≤ (s:ℝ)*(2*η)*vnorm x^2 := by
  by_cases hx : vnorm x = 0
  · rw [vnorm_eq_zero.mp hx,vnorm_zero]
    simp
  have hh := h _ (unitReal_norm x)
  simp only [unitReal,dotProduct_smul,smul_eq_mul,mul_pow,← mul_sum,inv_pow] at hh
  rw [inv_mul_le_iff₀ (sq_pos_of_ne_zero hx),mul_comm] at hh
  exact hh

def used (Y : Gauge G) (F : Directions G t) (a : Fin s → Signs t) :=
  fun l => direction Y F (a l)

lemma canonical_aux (hy : ∀ l, Y.adm (y l)) (hη : 0 < η) (he : η ≤ 1) (t : ℕ) :
    ∃ (F : Directions G t) (a : Fin s → Signs t),
      LowError y (used Y F a) η ∨
      ∑ l, excess Y (y l) (signedSum F (a l)) ≤ (s:ℝ)*(1-t*η^2) := by
  induction t with
  | zero =>
    let F : Directions G 0 := ⟨fun _ => 0,fun _ => by rw [vnorm_zero]; exact zero_le_one⟩
    refine ⟨F,fun _ _ => true,Or.inr ?_⟩
    simpa [signedSum] using sum_le_sum (s := (univ : Finset (Fin s)))
      (fun i _ => excess_zero (hy i))
  | succ t ih =>
    obtain ⟨F,a,h⟩ := ih
    by_cases hl : LowError y (used Y F a) η
    · let h0 : vnorm (0 : G → ℝ) ≤ 1 := by rw [vnorm_zero]; exact zero_le_one
      refine ⟨prepend F 0 h0,fun l => Fin.cons true (a l),Or.inl ?_⟩
      simpa only [LowError,used,direction,signedSum_cons,smul_zero,add_zero] using hl
    have hd := h.resolve_left hl
    unfold LowError at hl
    push Not at hl
    obtain ⟨x,hx,herr⟩ := hl
    have hx' : vnorm (η • x) ≤ 1 := by
      rw [vnorm_scale,abs_of_pos hη]
      exact (mul_le_of_le_one_right hη.le hx).trans he
    choose b hb using fun l => signed_step hη (hy l) hx (signedSum F (a l))
    refine ⟨prepend F _ hx',fun l => Fin.cons (b l) (a l),Or.inr ?_⟩
    simp only [signedSum_cons]
    refine (sum_le_sum (s := univ) (fun l _ => hb l)).trans ?_
    simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,← mul_sum,Nat.cast_succ]
    unfold used direction at herr
    linarith only [hd,mul_lt_mul_of_pos_left herr hη]

theorem canonical_list (hy : ∀ l, Y.adm (y l)) (hη : 0 < η) (he : η ≤ 1)
    (hs : 0 < (s:ℝ)) (ht : 1 < (t:ℝ)*η^2) :
    ∃ (F : Directions G t) (a : Fin s → Signs t), LowError y (used Y F a) η := by
  obtain ⟨F,a,h⟩ := canonical_aux hy hη he t
  refine ⟨F,a,h.resolve_right fun hh => ?_⟩
  exact (mul_neg_of_pos_of_neg hs (sub_neg.mpr ht)).not_ge
    ((sum_nonneg fun l _ => excess_nn (hy l) _).trans hh)

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Descent
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {G U : Type} [Fintype G] [Fintype U] {Y : Gauge G} {B : Matrix U G ℝ}
  {x z w : G → ℝ} {M a σ : ℝ}

structure StepFit (M a σ : ℝ) : Prop where
  size : 100 ≤ M
  step : 0 < a
  small : a ≤ 1
  tol : 0 < σ
  gram : a*M^2 ≤ 1
  err : 4*a*M^6 ≤ σ

lemma StepFit.pos (h : StepFit M a σ) : 0 < M := by linarith only [h.size]

lemma StepFit.unit (h : StepFit M a σ) : 1 ≤ M := by linarith only [h.size]

lemma StepFit.move (h : StepFit M a σ) {v : G → ℝ} (hv : vnorm v ≤ M^3) :
    vnorm (a • v)^2 ≤ a*σ/4 := by
  rw [vnorm_scale,abs_of_pos h.step,mul_pow]
  have he := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (vnorm_nn _) hv 2) (sq_nonneg a)
  linarith only [he,mul_le_mul_of_nonneg_left h.err h.step.le]

lemma gram_move (a : ℝ) (x w : G → ℝ) (B : Matrix U G ℝ) :
    vnorm (x - a • (Bᵀ *ᵥ (B *ᵥ x)) - w)^2 =
      vnorm (x-w)^2 + vnorm (a • (Bᵀ *ᵥ (B *ᵥ x)))^2 -
        2*a*((B *ᵥ x - B *ᵥ w) ⬝ᵥ (B *ᵥ x)) := by
  rw [sub_right_comm,vnorm_sub_sq _ (a • _),dotProduct_smul,smul_eq_mul,
    mv_dot,transpose_transpose,mulVec_sub]
  ring

lemma gram_contract (ha : 0 < a) (hm : 0 ≤ M) (hg : a*M^2 ≤ 1) (hb : Bound B M) :
    Small ((1 : Mat G) - a • (Bᵀ * B)) := by
  intro x
  rw [← vnorm_sq,← vnorm_sq,sub_mulVec,one_mulVec,smul_mulVec,← mulVec_mulVec]
  have he := gram_move a x 0 B
  simp only [sub_zero,mulVec_zero,← vnorm_sq,vnorm_scale,abs_of_pos ha,mul_pow] at he
  have hu := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (vnorm_nn _) (bound_tr hb hm (B *ᵥ x)) 2) (sq_nonneg a)
  have hi := mul_le_mul_of_nonneg_right hg (mul_nonneg ha.le (sq_nonneg (vnorm (B *ᵥ x))))
  linarith only [he,hu,hi,mul_nonneg ha.le (sq_nonneg (vnorm (B *ᵥ x)))]

lemma gram_descend (h : StepFit M a σ) (hb : Bound B M)
    (hx : vnorm x ≤ M) (hw : vnorm (B *ᵥ w) ≤ 1)
    (hf : 1+σ ≤ vnorm (B *ᵥ x)^2) :
    vnorm (x - a • (Bᵀ *ᵥ (B *ᵥ x)) - w)^2 ≤ vnorm (x-w)^2 - a*σ/2 := by
  have hh := h.pos
  have hp : vnorm (Bᵀ *ᵥ (B *ᵥ x)) ≤ M^3 :=
    (bound_tr hb hh.le _).trans ((mul_le_mul_of_nonneg_left
      ((hb x).trans (mul_le_mul_of_nonneg_left hx hh.le)) hh.le).trans_eq (by ring))
  have hu : σ ≤ 2*((B *ᵥ x - B *ᵥ w) ⬝ᵥ (B *ᵥ x)) := by
    have hi := sq_nonneg (vnorm (B *ᵥ w - B *ᵥ x))
    rw [vnorm_sub_sq] at hi
    rw [sub_dotProduct,← vnorm_sq]
    nlinarith only [hi,hf,hw,vnorm_nn (B *ᵥ w)]
  rw [gram_move a]
  linarith only [h.move hp,mul_le_mul_of_nonneg_left hu h.step.le,mul_pos h.step h.tol]

lemma near_inner (h : StepFit M a σ) (hz : vnorm z ≤ M)
    (hx : gaugeValue Y x ≤ 1+2*σ) :
    (z-project Y z) ⬝ᵥ (x-project Y z) ≤ 4*σ*M := by
  have hp : 0 < 1+2*σ := by linarith only [h.tol]
  have hw := (project_adm Y z).1
  have hi : Y.adm ((1+2*σ)⁻¹ • x) := by
    rw [adm_iff,value_scale,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact hx
  have he := project_inner z hi
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonpos,
    inv_mul_le_iff₀ hp] at he
  have hc := (le_abs_self _).trans ((dot_bound (z-project Y z) (project Y z)).trans
    ((mul_le_of_le_one_right (vnorm_nn _) hw).trans ((vnorm_sub _ _).trans
      (by linarith only [hw,hz,h.unit] : _ ≤ 2*M))))
  rw [dotProduct_sub]
  linarith only [he,mul_le_mul_of_nonneg_left hc h.tol.le]

lemma near_descend (h : StepFit M a σ) (hz : vnorm z ≤ M)
    (hx : vnorm x ≤ M) (hy : gaugeValue Y x ≤ 1+2*σ) :
    vnorm (x + a • (z-x) - project Y z)^2 ≤
      vnorm (x-project Y z)^2 - 2*a*vnorm (x-project Y z)^2 + 9*a*σ*M := by
  let w := project Y z
  have hp : vnorm (z-x) ≤ M^3 := by
    refine (vnorm_sub _ _).trans ?_
    have hi := (pow_le_pow_right₀ h.unit (by decide : 2 ≤ 3))
    nlinarith only [hi,h.size,hz,hx]
  have he : (x-w) ⬝ᵥ (z-x) = (z-w) ⬝ᵥ (x-w) - vnorm (x-w)^2 := by
    rw [dotProduct_comm,vnorm_sq,show z-x=(z-w)-(x-w) by abel,sub_dotProduct]
  change vnorm (x + a • (z-x) - w)^2 ≤ _
  rw [show x + a • (z-x) - w = (x-w) + a • (z-x) by abel,
    vnorm_add_sq,dotProduct_smul,smul_eq_mul,he]
  have hf := mul_le_mul_of_nonneg_left (near_inner h hz hy) h.step.le
  unfold w
  linarith only [h.move hp,hf,mul_le_mul_of_nonneg_left h.unit
    (mul_pos h.step h.tol).le,mul_pos h.step h.tol]

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Words
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {G : Type} [Fintype G] {Y : Gauge G} {A : Mat G} {x z z' : G → ℝ}
  {M a σ : ℝ} {n : ℕ}

abbrev Letter (Y : Gauge G) := Option (Option (Option Y.J))
abbrev Word (Y : Gauge G) (n : ℕ) := Fin n → Letter Y

def advance (Y : Gauge G) (a : ℝ) (A : Mat G) : Letter Y → Mat G
  | none => A
  | some none => (1-a) • A + a • (1 : Mat G)
  | some (some j) => ((1 : Mat G) - a • ((observe Y j)ᵀ * observe Y j)) * A

def run (Y : Gauge G) (a : ℝ) : ∀ {n : ℕ}, Word Y n → Mat G
  | 0, _ => 0
  | n+1, w => advance Y a (run Y a (n := n) (Fin.tail w)) (w 0)

lemma run_cons (Y : Gauge G) (a : ℝ) (w : Word Y n) (b : Letter Y) :
    run Y a (Fin.cons b w) = advance Y a (run Y a w) b := by
  simp only [run,Fin.tail_cons,Fin.cons_zero]

lemma advance_apply (Y : Gauge G) (a : ℝ) (A : Mat G) (x : G → ℝ) :
    advance Y a A (some none) *ᵥ x = (A *ᵥ x) + a • (x - A *ᵥ x) := by
  rw [advance,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
  module

lemma advance_small (h : StepFit M a σ) (hY : ∀ j, Bound (Y.B j) M)
    (ha : Small A) (b : Letter Y) : Small (advance Y a A b) := by
  match b with
  | none => exact ha
  | some none =>
    intro x
    rw [← vnorm_sq,← vnorm_sq,advance,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
    refine pow_le_pow_left₀ (vnorm_nn _) ((vnorm_add _ _).trans ?_) _
    rw [vnorm_scale,vnorm_scale,abs_of_nonneg (sub_nonneg.mpr h.small),abs_of_pos h.step]
    have hh : vnorm (A *ᵥ x) ≤ vnorm x := sqrt_le_sqrt (ha x)
    linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h.small)]
  | some (some j) =>
    exact (gram_contract h.step h.pos.le h.gram (observed_bound h.unit hY j)).comp ha

lemma run_small (h : StepFit M a σ) (hY : ∀ j, Bound (Y.B j) M)
    (w : Word Y n) : Small (run Y a w) := by
  induction n with
  | zero =>
    intro x
    rw [run,zero_mulVec,zero_dotProduct]
    exact dot_nn _
  | succ n ih => rw [run]; exact advance_small h hY (ih _) _

def distSq (Y : Gauge G) (A : Mat G) (z : G → ℝ) :=
  vnorm (A *ᵥ z - project Y z)^2

lemma distSq_nn (Y : Gauge G) (A : Mat G) (z : G → ℝ) : 0 ≤ distSq Y A z :=
  sq_nonneg _

lemma distSq_zero (Y : Gauge G) (z : G → ℝ) : distSq Y 0 z ≤ 1 := by
  rw [distSq,zero_mulVec,vnorm_sub_sq,zero_dotProduct,vnorm_zero]
  linarith only [pow_le_pow_left₀ (vnorm_nn _) (project_adm Y z).1 2]

def over (Y : Gauge G) (A : Mat G) (z : G → ℝ) (j : Option Y.J) :=
  vnorm (observe Y j *ᵥ (A *ᵥ z))^2

lemma distSq_decrease (h : StepFit M a σ) (hY : ∀ j, Bound (Y.B j) M)
    (hA : Small A) (hz : vnorm z ≤ M)
    (j : Option Y.J) (hf : 1+σ ≤ over Y A z j) :
    distSq Y (advance Y a A (some (some j))) z ≤ distSq Y A z - a*σ/2 := by
  rw [distSq,advance,← mulVec_mulVec,sub_mulVec,one_mulVec,smul_mulVec,← mulVec_mulVec]
  exact gram_descend h (observed_bound h.unit hY j) ((sqrt_le_sqrt (hA z)).trans hz)
    ((observed_value _ _ _).trans (adm_iff.mp (project_adm Y z))) hf

lemma distSq_near (h : StepFit M a σ)
    (hA : Small A) (hz : vnorm z ≤ M)
    (hf : ∀ j, over Y A z j ≤ 1+2*σ) :
    distSq Y (advance Y a A (some none)) z ≤
      distSq Y A z - 2*a*distSq Y A z + 9*a*σ*M := by
  rw [distSq,advance_apply]
  have hi : 1 ≤ 1+2*σ := by linarith only [h.tol]
  apply near_descend h hz ((sqrt_le_sqrt (hA z)).trans hz)
  apply value_le
  intro j
  exact le_of_sq_le_sq ((hf j).trans (le_self_pow₀ hi (by decide))) (zero_le_one.trans hi)

lemma advance_both (h : StepFit M a σ) (hY : ∀ j, Bound (Y.B j) M)
    (hA : Small A) (hz : vnorm z ≤ M) (hz' : vnorm z' ≤ M)
    (hc : ∀ j, |over Y A z j - over Y A z' j| ≤ σ)
    (hd : 20*σ*M < distSq Y A z + distSq Y A z') :
    ∃ b, distSq Y (advance Y a A b) z + distSq Y (advance Y a A b) z' ≤
      distSq Y A z + distSq Y A z' - a*σ := by
  by_cases hv : ∃ j, 1+σ ≤ over Y A z j ∧ 1+σ ≤ over Y A z' j
  · obtain ⟨j,h₁,h₂⟩ := hv
    refine ⟨some (some j),?_⟩
    linarith only [distSq_decrease h hY hA hz j h₁, distSq_decrease h hY hA hz' j h₂]
  have hi (j) : over Y A z j ≤ 1+2*σ ∧ over Y A z' j ≤ 1+2*σ := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hc j)
    have hj := not_and_or.mp (not_exists.mp hv j)
    rcases hj with h'|h' <;> constructor <;> linarith only [h₁,h₂,h',h.tol]
  refine ⟨some none,?_⟩
  linarith only [distSq_near h hA hz (fun j => (hi j).1),
    distSq_near h hA hz' (fun j => (hi j).2),mul_lt_mul_of_pos_left hd h.step,
    mul_le_mul_of_nonneg_left h.unit (mul_pos h.step h.tol).le,mul_pos h.step h.tol]

lemma word_aux (h : StepFit M a σ) (hY : ∀ j, Bound (Y.B j) M)
    (hz : vnorm z ≤ M) (hz' : vnorm z' ≤ M)
    (hc : ∀ (w : Word Y n) j, |over Y (run Y a w) z j - over Y (run Y a w) z' j| ≤ σ) :
    ∃ w : Word Y n, distSq Y (run Y a w) z + distSq Y (run Y a w) z' ≤ 20*σ*M ∨
      distSq Y (run Y a w) z + distSq Y (run Y a w) z' ≤ 2-n*(a*σ) := by
  induction n with
  | zero =>
    refine ⟨fun _ => none,Or.inr ?_⟩
    simp only [run,Nat.cast_zero,zero_mul,sub_zero]
    linarith only [distSq_zero Y z,distSq_zero Y z']
  | succ n ih =>
    have hm (w : Word Y n) : run Y a (Fin.cons none w) = run Y a w := by
      rw [run_cons,advance]
    have he (w : Word Y n) (j) :
        |over Y (run Y a w) z j - over Y (run Y a w) z' j| ≤ σ := by
      simpa only [hm] using hc (Fin.cons none w) j
    obtain ⟨w,hw⟩ := ih he
    by_cases hd : distSq Y (run Y a w) z + distSq Y (run Y a w) z' ≤ 20*σ*M
    · exact ⟨Fin.cons none w,Or.inl (by rwa [hm])⟩
    obtain ⟨b,hb⟩ := advance_both h hY (run_small h hY w) hz hz' (he w) (lt_of_not_ge hd)
    refine ⟨Fin.cons b w,Or.inr ?_⟩
    rw [run_cons,Nat.cast_succ]
    linarith only [hb,hw.resolve_left hd]

theorem common_word (h : StepFit M a σ) (hY : ∀ j, Bound (Y.B j) M)
    (hz : vnorm z ≤ M) (hz' : vnorm z' ≤ M)
    (hn : 2 < (n:ℝ)*(a*σ))
    (hc : ∀ (w : Word Y n) j, |over Y (run Y a w) z j - over Y (run Y a w) z' j| ≤ σ) :
    ∃ w : Word Y n, distSq Y (run Y a w) z + distSq Y (run Y a w) z' ≤ 20*σ*M := by
  obtain ⟨w,hw⟩ := word_aux h hY hz hz' hc
  exact ⟨w,hw.resolve_right fun hi => (sub_neg.mpr hn).not_ge
    ((add_nonneg (distSq_nn _ _ _) (distSq_nn _ _ _)).trans hi)⟩

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Linear
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
  {A : Matrix U V ℝ} {B : Matrix V W ℝ} {R S : ℝ}

lemma Bound.mono (h : Bound A R) (hh : R ≤ S) : Bound A S :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right hh (vnorm_nn _))

lemma Bound.comp (h : Bound A R) (g : Bound B S) (hr : 0 ≤ R) :
    Bound (A * B) (R*S) := by
  intro v
  rw [← mulVec_mulVec,mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left (g v) hr)

lemma bounded_small (h : Small A) : Bound A 1 := by
  intro v
  rw [one_mul]
  exact sqrt_le_sqrt (h v)

lemma Bound.small (h : Bound A 1) : Small A := by
  intro v
  rw [← vnorm_sq,← vnorm_sq]
  exact pow_le_pow_left₀ (vnorm_nn _) ((h _).trans_eq (one_mul _)) _

lemma Bound.post (h : Bound A R) (g : Small B) (hr : 0 ≤ R) :
    Bound (A * B) R := by simpa only [mul_one] using h.comp (bounded_small g) hr

lemma Bound.pre (h : Bound B S) (g : Small A) : Bound (A * B) S := by
  simpa only [one_mul] using (bounded_small g).comp h zero_le_one

lemma Bound.scale (h : Bound A R) (s : ℝ) : Bound (s • A) (|s| * R) := by
  intro v
  rw [smul_mulVec,vnorm_scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg s)

lemma Bound.contract (h : Bound A R) (hr : 0 < R) : Small (R⁻¹ • A) := by
  apply Bound.small
  simpa only [abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne'] using h.scale R⁻¹

namespace Coord

lemma insert_bound (v : U → ℝ) :
    Bound (insertLeft (U := V) v) (vnorm v) := by
  intro x
  rw [insertLeft_apply,vnorm_prod]

lemma append_bound (v : V → ℝ) :
    Bound (appendVec (ι := U) v) (vnorm v) := by
  intro x
  rw [appendVec_mul,mul_comm]
  exact (vnorm_prod x v).le

def sliceM (G : Type) (x : U → ℝ) : Matrix G (U × G) ℝ := (insertLeft x)ᵀ

lemma sliceM_apply (x : U → ℝ) (z : U × V → ℝ) :
    sliceM V x *ᵥ z = slice x z := by
  funext j
  simp [sliceM,slice,mulVec,dotProduct,Fintype.sum_prod_type,insertLeft,ite_mul]

lemma sliceM_bound (G : Type) [Fintype G] (x : U → ℝ) :
    Bound (sliceM G x) (vnorm x) := bound_tr (insert_bound _) (vnorm_nn _)

lemma slice_norm (x : U → ℝ) (z : U × V → ℝ) :
    vnorm (slice x z) ≤ vnorm x*vnorm z := by
  rw [← sliceM_apply]
  exact sliceM_bound _ _ _

end Coord

end LogRank.ScaleTransfer
end

-- LogRank.ScaleTransfer.Bundle
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G I J X : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {s : ℕ}

def feasible (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ)
    (β : I → G → ℝ) (α : ℝ) (x : H → ℝ) : Prop :=
  vnorm x ≤ 1 ∧ ∀ i, Pass N C α x (β i)

def ceiling (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (β : I → G → ℝ)
    (α : ℝ) (w : ∀ j, W j → ℝ) (h : ℝ) : Prop :=
  ∀ x y, feasible N C β α x → Y.adm y →
    |product w ⬝ᵥ (C *ᵥ prodVec x y)| ≤ h

def Hilbert (N : Gauge (∀ j, W j)) (Y : Gauge G) : Prop :=
  (∀ y, vnorm y ≤ 1 → Y.adm y) ∧
    ∀ z : (∀ j, W j) → ℝ, ∀ r, Tests N (lift z) r ↔ vnorm z ≤ r

structure Candidate (N : Gauge (∀ j, W j)) (Y : Gauge G)
    (C : Matrix (∀ j, W j) (H × G) ℝ) (β : I → G → ℝ)
    (F α Q : ℝ) (p : Fin s → H → ℝ) (y : Fin s → G → ℝ) : Prop where
  first : ∀ l, feasible N C β α (p l)
  second : ∀ l, Y.adm (y l)
  cert : ∃ (w : ∀ j, W j → ℝ) (h : ℝ), N.adm (product w) ∧ Q ≤ h ∧
    2*h/3 ≤ (∑ l, product w ⬝ᵥ (C *ᵥ prodVec (p l) (y l))) / (s:ℝ) ∧
    ceiling N Y C β α w h ∧
    (ceiling N Y C β (α*F) w ((F/gap)*h) ∨ Hilbert N Y)

def Violates (N : Gauge (∀ j, W j)) (C : Matrix (∀ j, W j) (H × G) ℝ) (α : ℝ)
    (p : Fin s → H → ℝ) (y : Fin s → G → ℝ) : Prop :=
  ¬Tests N (lift (∑ l, C *ᵥ prodVec (p l) (y l))) ((s:ℝ)*(100*α))

def BundlePrinciple : Prop :=
  ∀ {H G I J X : Type} [Fintype H] [Fintype G] [Fintype I] [Fintype J] [Fintype X]
    {W : J → Type} [∀ j, Fintype (W j)] {s T u : ℕ}
    {μ : Law X} {N : Gauge (∀ j, W j)} {Y : Gauge G}
    {C : Matrix (∀ j, W j) (H × G) ℝ} {β : I → G → ℝ}
    {p : X → Fin s → H → ℝ} {y : X → Fin s → G → ℝ}
    {K D f F α Q R L : ℝ},
    2 ≤ K → 1 ≤ D → 0 < f → F^2 ≤ (2:ℝ)^u →
    (T:ℝ)^128 ≤ K^(f/32) →
    (Fintype.card H:ℝ) ≤ K^D → (Fintype.card G:ℝ) ≤ K^D →
    1 ≤ R → 0 < (s:ℝ) → (s:ℝ) ≤ K → 0 < α → 0 < Q →
    100*α ≤ Q*precision (rate u D f) →
    R ≤ L → (s:ℝ)*R/α ≤ L → (s:ℝ)*R/Q ≤ L →
    Budget T (Fintype.card J) (Fintype.card (Fin s × I))
      (Fintype.card (Fin s → Option Y.J)) (Fintype.card N.J) F L (rate u D f) →
    logCard (Fin s → Option I) ≤ T →
    Bound C R → (∀ j, Bound (Y.B j) R) → (∀ j, Bound (N.B j) R) →
    (∀ i, Y.adm (β i)) →
    (∀ x, 0 < μ x → Candidate N Y C β F α Q (p x) (y x)) →
    ∃ b : Fin s → G → ℝ, (∀ l, Y.adm (b l)) ∧
      exp (-(K^f/2)) < μ.prob (fun x => Violates N C α (p x) b)

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.ScoreData
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G I : Type} [Fintype H] [Fintype G]
  {Y : Gauge G} {M R a σ : ℝ} {t n : ℕ}

abbrev ScoreSpace (H G : Type) (t : ℕ) := (Fin t × G) ⊕ (H × G)

structure ScoreData (H G : Type) [Fintype H] [Fintype G] (t : ℕ) (R : ℝ) where
  F : Directions G t
  Z : H × G → ℝ
  bound : vnorm Z ≤ R

namespace ScoreData

def vec (d : ScoreData H G t R) : ScoreSpace H G t → ℝ :=
  Sum.elim (fun i => d.F.val i.1 i.2) d.Z

def signRead (H G : Type) [Fintype H] [Fintype G] (b : Signs t) :
    Matrix G (ScoreSpace H G t) ℝ :=
  sliceM G (fun i => signR (b i)) * read ⟨Sum.inl,Sum.inl_injective⟩

def dataRead (G : Type) [Fintype G] (t : ℕ) (x : H → ℝ) :
    Matrix G (ScoreSpace H G t) ℝ :=
  sliceM G x * read ⟨Sum.inr,Sum.inr_injective⟩

lemma signRead_apply (d : ScoreData H G t R) (b : Signs t) :
    signRead H G b *ᵥ d.vec = signedSum d.F b := by
  rw [signRead,← mulVec_mulVec,read_apply,sliceM_apply]
  funext i
  simp [slice,signedSum,vec]

lemma dataRead_apply (d : ScoreData H G t R) (x : H → ℝ) :
    dataRead G t x *ᵥ d.vec = slice x d.Z := by
  rw [dataRead,← mulVec_mulVec,read_apply,sliceM_apply]
  rfl

lemma signRead_bound (H G : Type) [Fintype H] [Fintype G] (b : Signs t)
    (h : 1 ≤ M) (ht : (t:ℝ) ≤ M) : Bound (signRead H G b) M := by
  refine ((sliceM_bound _ _).post (read_small _) (vnorm_nn _)).mono ?_
  apply le_of_sq_le_sq _ (zero_le_one.trans h)
  rw [vnorm_sq,dot_sq]
  have hi : ∀ i, (signR (b i))^2 = 1 := fun i => by
    rw [← sq_abs,sign_abs,one_pow]
  simp only [hi,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact ht.trans (le_self_pow₀ h (by decide))

lemma dataRead_small (G : Type) [Fintype G] (t : ℕ) {x : H → ℝ}
    (hx : vnorm x ≤ 1) : Small (dataRead G t x) :=
  (((sliceM_bound _ _).post (read_small _) (vnorm_nn _)).mono hx).small

lemma vec_norm (d : ScoreData H G t R) (hm : 100 ≤ M)
    (ht : (t:ℝ) ≤ M) (hr : R ≤ M) : vnorm d.vec ≤ M^2 := by
  have he : vnorm d.vec^2 = ∑ i, vnorm (d.F.val i)^2 + vnorm d.Z^2 := by
    simp only [vnorm_sq,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,vec,
      Sum.elim_inl,Sum.elim_inr]
  have hh : ∑ i, vnorm (d.F.val i)^2 ≤ (t:ℝ) := by
    simpa using sum_le_sum (s := univ) (fun i _ =>
      pow_le_pow_left₀ (vnorm_nn _) (d.F.property i) 2)
  have hm' : 1 ≤ M := by linarith only [hm]
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [he]
  have hp := pow_le_pow_left₀ (vnorm_nn _) (d.bound.trans hr) 2
  have hu : M^2 * M^2 ≥ 2*M^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hm]) (sq_nonneg _)
  nlinarith only [hu,hh,ht,hp,le_self_pow₀ hm' (by decide : 2 ≠ 0)]

end ScoreData

abbrev ScoreIndex (Y : Gauge G) (I : Type) (t n : ℕ) :=
  Signs t × Word Y n × (Option Y.J ⊕ I)

open ScoreData

def wordRead (H : Type) [Fintype H] (Y : Gauge G) (a : ℝ)
    (b : Signs t) (w : Word Y n) : Matrix G (ScoreSpace H G t) ℝ :=
  run Y a w * signRead H G b

def scoreOp (Y : Gauge G) (a : ℝ) (x : I → H → ℝ)
    (i : ScoreIndex Y I t n) : Mat (ScoreSpace H G t) :=
  let A := wordRead H Y a i.1 i.2.1
  match i.2.2 with
  | .inl j => (observe Y j * A)ᵀ * (observe Y j * A)
  | .inr k => Aᵀ * dataRead G t (x k)

lemma op_observe (Y : Gauge G) (a : ℝ) (x : I → H → ℝ)
    (d : ScoreData H G t R) (b : Signs t) (w : Word Y n) (j : Option Y.J) :
    quad (scoreOp Y a x (b,w,.inl j)) d.vec = over Y (run Y a w) (signedSum d.F b) j := by
  simp only [scoreOp,quad_gram,wordRead,← mulVec_mulVec,signRead_apply,over,vnorm_sq]

lemma op_pair (Y : Gauge G) (a : ℝ) (x : I → H → ℝ)
    (d : ScoreData H G t R) (b : Signs t) (w : Word Y n) (k : I) :
    quad (scoreOp Y a x (b,w,.inr k)) d.vec =
      (run Y a w *ᵥ signedSum d.F b) ⬝ᵥ slice (x k) d.Z := by
  simp only [scoreOp,quad,wordRead,← mulVec_mulVec,mv_dot,transpose_transpose,
    signRead_apply,dataRead_apply]

lemma scoreOp_bound (h : StepFit M a σ) (hY : ∀ j, Bound (Y.B j) M)
    (ht : (t:ℝ) ≤ M) {x : I → H → ℝ} (hx : ∀ i, vnorm (x i) ≤ 1)
    (i : ScoreIndex Y I t n) : Bound (scoreOp Y a x i) (M^4) := by
  rcases i with ⟨b,w,j|k⟩
  · have hh := (signRead_bound H G b h.unit ht).pre (run_small h hY w)
    have hu := (observed_bound h.unit hY j).comp hh h.pos.le
    exact ((bound_tr hu (mul_nonneg h.pos.le h.pos.le)).comp hu
      (mul_nonneg h.pos.le h.pos.le)).mono (by ring_nf; exact le_rfl)
  have hh := (signRead_bound H G b h.unit ht).pre (run_small h hY w)
  exact ((bound_tr hh h.pos.le).post (dataRead_small G t (hx k)) h.pos.le).mono
    (le_self_pow₀ h.unit (by decide))

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Scores
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G I : Type} [Fintype H] [Fintype G]
  {Y : Gauge G} {M R a σ ρ δ : ℝ} {t n : ℕ} {x : I → H → ℝ}
  {v : H → ℝ} {y : G → ℝ} {Z : H × G → ℝ}

def response (v : H → ℝ) (y : G → ℝ) (Z : H × G → ℝ) := prodVec v y ⬝ᵥ Z

lemma response_bound (hv : vnorm v ≤ 1) (hy : vnorm y ≤ 1)
    (hz : vnorm Z ≤ R) : |response v y Z| ≤ R :=
  (dot_bound _ _).trans ((mul_le_of_le_one_left (vnorm_nn _)
    (by rw [vnorm_prod]; exact (mul_le_of_le_one_left (vnorm_nn _) hv).trans hy)).trans hz)

lemma response_approx (hv : vnorm v ≤ 1) (hz : vnorm Z ≤ M)
    {z : G → ℝ} (hy : vnorm (z-y) ≤ ρ) :
    |z ⬝ᵥ slice v Z - response v y Z| ≤ ρ*M := by
  have he := (slice_norm v Z).trans ((mul_le_of_le_one_left (vnorm_nn _) hv).trans hz)
  rw [response,slice_dot,← sub_dotProduct]
  exact (dot_bound _ _).trans (mul_le_mul hy he (vnorm_nn _) ((vnorm_nn _).trans hy))

def score (Y : Gauge G) (F : Directions G t) (Z : H × G → ℝ) (v : H → ℝ) :=
  univ.sup' univ_nonempty (fun b => response v (direction Y F b) Z ^ 2)

lemma score_le {F : Directions G t}
    (h : ∀ b, response v (direction Y F b) Z ^ 2 ≤ R) : score Y F Z v ≤ R :=
  sup'_le _ _ fun b _ => h b

lemma le_score (Y : Gauge G) (F : Directions G t) (Z : H × G → ℝ)
    (v : H → ℝ) (b : Signs t) :
    response v (direction Y F b) Z ^ 2 ≤ score Y F Z v :=
  le_sup' (fun l => response v (direction Y F l) Z ^ 2) (mem_univ b)

lemma score_nn (Y : Gauge G) (F : Directions G t) (Z : H × G → ℝ)
    (v : H → ℝ) : 0 ≤ score Y F Z v :=
  (sq_nonneg _).trans (le_score Y F Z v (fun _ => false))

lemma score_bound (Y : Gauge G) (F : Directions G t) (hv : vnorm v ≤ 1)
    (hz : vnorm Z ≤ R) : |score Y F Z v| ≤ R^2 := by
  rw [abs_of_nonneg (score_nn _ _ _ _)]
  exact score_le fun b => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (response_bound hv (direction_adm Y F b).1 hz) _

lemma close_squares {x y u v r : ℝ}
    (hx : |x| ≤ M) (hy : |y| ≤ M)
    (hu : |u-x| ≤ r) (hv : |v-y| ≤ r) (hh : |u-v| ≤ σ) :
    x^2 ≤ y^2 + 2*M*(2*r+σ) := by
  have hd : |x-y| ≤ 2*r+σ := by
    rw [abs_le]
    obtain ⟨l₁,l₂⟩ := abs_le.mp hu
    obtain ⟨m₁,m₂⟩ := abs_le.mp hv
    obtain ⟨n₁,n₂⟩ := abs_le.mp hh
    constructor <;> linarith
  have hs := (abs_add_le x y).trans ((add_le_add hx hy).trans_eq (two_mul M).symm)
  rw [← sub_le_iff_le_add',sq_sub_sq]
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul hs hd (abs_nonneg _) ((abs_nonneg _).trans hs)))

structure ScoreFit (M a σ ρ δ : ℝ) (n : ℕ) : Prop extends StepFit M a σ where
  count : 2 < (n:ℝ)*(a*σ)
  radius : 0 ≤ ρ
  distance : 20*σ*M ≤ ρ^2
  error : 2*M*(2*(ρ*M)+σ) ≤ δ

variable {d d' : ScoreData H G t R}

theorem score_close (h : ScoreFit M a σ ρ δ n)
    (hY : ∀ j, Bound (Y.B j) M) (ht : (t:ℝ) ≤ M) (hr : R ≤ M)
    (hx : ∀ i, vnorm (x i) ≤ 1)
    (hc : ∀ i : ScoreIndex Y I t n,
      |quad (scoreOp Y a x i) d.vec - quad (scoreOp Y a x i) d'.vec| ≤ σ) (k : I) :
    score Y d.F d.Z (x k) ≤ score Y d'.F d'.Z (x k) + δ := by
  apply score_le
  intro b
  have hh (w : Word Y n) j :
      |over Y (run Y a w) (signedSum d.F b) j -
        over Y (run Y a w) (signedSum d'.F b) j| ≤ σ := by
    simpa only [op_observe] using hc (b,w,.inl j)
  obtain ⟨w,hw⟩ := common_word h.toStepFit hY ((signedSum_norm d.F b).trans ht)
    ((signedSum_norm d'.F b).trans ht) h.count hh
  have h₁ := (le_add_of_nonneg_right (distSq_nn _ _ _)).trans (hw.trans h.distance)
  have h₂ := (le_add_of_nonneg_left (distSq_nn _ _ _)).trans (hw.trans h.distance)
  have he := hc (b,w,.inr k)
  rw [op_pair,op_pair] at he
  have hv := hx k
  have hp := d.bound.trans hr
  have hp' := d'.bound.trans hr
  exact (close_squares (response_bound hv (direction_adm Y d.F b).1 hp)
    (response_bound hv (direction_adm Y d'.F b).1 hp')
    (response_approx hv hp (le_of_sq_le_sq h₁ h.radius))
    (response_approx hv hp' (le_of_sq_le_sq h₂ h.radius)) he).trans
    (add_le_add (le_score Y d'.F d'.Z _ b) h.error)

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.SamplingSizes
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G I : Type} [Fintype H] [Fintype G] [Fintype I] {Y : Gauge G}
  {M t : ℕ} {T : ℝ}

lemma step_params (h : 100 ≤ T) : StepFit T (1/T^32) (1/T^16) := by
  have hp : 0 < T := by linarith
  have hu : 1 ≤ T := by linarith
  refine ⟨h,by positivity,(div_le_one (by positivity)).mpr (one_le_pow₀ hu),
    by positivity,?_,?_⟩
  · rw [div_mul_eq_mul_div,one_mul,div_le_one (by positivity)]
    exact pow_le_pow_right₀ hu (by decide)
  field_simp
  exact (by linarith only [h] : 4 ≤ T).trans (le_self_pow₀ hu (by decide))

lemma score_params (h : 100 ≤ (M:ℝ)) :
    ScoreFit M (1/(M:ℝ)^32) (1/(M:ℝ)^16) (1/(M:ℝ)^6) (1/M) (M^50) := by
  have hp : 0 < (M:ℝ) := by linarith
  have hu : 1 ≤ (M:ℝ) := by linarith
  refine ⟨step_params h,?_,by positivity,?_,?_⟩
  · push_cast
    field_simp
    nlinarith only [h]
  · field_simp
    exact (by linarith only [h] : (20:ℝ) ≤ M).trans (le_self_pow₀ hu (by decide))
  have he : 1/(M:ℝ)^16 ≤ (1/(M:ℝ)^6)*M := by
    field_simp
    exact one_le_pow₀ hu
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) he) (by positivity : 0 ≤ 2*(M:ℝ))).trans ?_
  field_simp
  nlinarith only [h,le_self_pow₀ hu (by decide : 3 ≠ 0)]

lemma score_space_size (h : 100 ≤ (M:ℝ))
    (hH : logCard H ≤ M) (hG : logCard G ≤ M) (ht : (t:ℝ) ≤ M) :
    logCard (ScoreSpace H G t) ≤ (M:ℝ)^64 := by
  have h₂ : 2 ≤ (M:ℝ) := by linarith
  have hx := Fits.small h₂ (logCard_nn H) hH
  have hy := Fits.small h₂ (logCard_nn G) hG
  have hu := Fits.small h₂ (Nat.cast_nonneg (α := ℝ) t) ht
  exact ((hu.finType.prodType hy).sumType (hx.prodType hy)).upper (by decide)

omit [Fintype G] in
lemma score_index_size (h : 100 ≤ (M:ℝ))
    (hI : logCard I ≤ M) (hY : logCard Y.J ≤ M) (ht : (t:ℝ) ≤ M) :
    logCard (ScoreIndex Y I t (M^50)) ≤ (M:ℝ)^64 := by
  have h₂ : 2 ≤ (M:ℝ) := by linarith
  have h₄ : 4 ≤ (M:ℝ) := by linarith
  have hx := Fits.small h₂ (logCard_nn I) hI
  have hy := Fits.small h₂ (logCard_nn Y.J) hY
  have hu := Fits.small h₂ (Nat.cast_nonneg (α := ℝ) t) ht
  have hn : Fits (M:ℝ) ((M^50:ℕ):ℝ) 50 := by
    rw [Nat.cast_pow]
    exact (Fits.self h₂).pow 50
  have hs := hu.finFun (Fits.boolean h₄) h₄
  have hw := hn.finFun hy.optType.optType.optType h₄
  exact (hs.prodType (hw.prodType (hy.optType.sumType hx))).upper (by decide)

lemma quad_unscale {A : Mat H} {x y : H → ℝ} (h : 0 < T)
    (hh : |quad ((T^4)⁻¹ • A) ((T^2)⁻¹ • x) - quad ((T^4)⁻¹ • A) ((T^2)⁻¹ • y)| ≤
      1/T^24) : |quad A x - quad A y| ≤ 1/T^16 := by
  rw [quad_scale,quad_scale,quad_smul,quad_smul,← mul_sub,← mul_sub,abs_mul,abs_mul,
    abs_of_pos (by positivity),abs_of_pos (by positivity),inv_pow,
    inv_mul_le_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity)] at hh
  exact hh.trans_eq (by field_simp)

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleSample.Concentrate
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Packing

variable {X M V : Type} [Fintype X] [Fintype M] [Fintype V] {S ε : ℝ}

lemma simultaneous (ν : Law X) (g : M → X → ℝ) (t : ℝ) :
    1 ≤ ν.prob (fun x => ∀ m, |g m x| ≤ t) +
      ∑ m, ν.prob (fun x => t < |g m x|) := by
  simp only [Law.prob_E]
  rw [← Law.E_sum,← Law.E_add]
  refine ν.le_E_of_forall_le fun x _ => ?_
  have hn (i : M) (_ : i ∈ univ) : (0:ℝ) ≤ if t < |g i x| then 1 else 0 := by
    split <;> norm_num
  split
  · exact le_add_of_nonneg_right (sum_nonneg hn)
  rename_i h
  push Not at h
  obtain ⟨i,hi⟩ := h
  rw [zero_add]
  exact (ite_eq_left hi : (if t < |g i x| then (1:ℝ) else 0) = 1).symm.le.trans
    (single_le_sum hn (mem_univ i))

def scale (S : ℝ) := 16*S^3

lemma scale_pos (h : 100 ≤ S) : 0 < scale S := by
  have hs : 0 < S := by linarith
  unfold scale
  positivity

lemma tail_cost (h : 100 ≤ S) (he : 1/S ≤ ε)
    (hM : log (2 + (Fintype.card M : ℝ)) ≤ S) :
    Fintype.card M * (2 * exp (-(scale S ^ (1:ℝ)) * (ε/2)^2)) ≤ (1:ℝ)/2 := by
  have hs : 0 < S := by linarith
  have ht : 1 ≤ S*ε := by rwa [mul_comm,← div_le_iff₀ hs]
  have hu : 4*S ≤ scale S * (ε/2)^2 := by
    unfold scale
    have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ ht (n := 2)) hs.le
    linarith only [hh]
  have hm := (log_le_iff_le_exp (by positivity)).mp hM
  have hh : (Fintype.card M : ℝ) ≤ exp S := by linarith only [hm]
  rw [Real.rpow_one,neg_mul]
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  rw [mul_left_comm,← exp_add,← sub_eq_add_neg,← neg_sub,exp_neg,← div_eq_mul_inv,
    div_le_div_iff₀ (exp_pos _) (by norm_num),one_mul]
  linarith only [hu,h,add_one_le_exp (scale S * (ε/2)^2 - S)]

lemma scale_cost (V : Type) [Fintype V] (h : 100 ≤ S)
    (hv : log (2 + (Fintype.card V : ℝ)) ≤ S) :
    16*(scale S)^(1:ℝ) * packedEnergy Unit ^ 2 *
      log (Fintype.card (Packed (fun _ : Unit => V)) : ℝ) ≤ S^8 := by
  have hs : 2 ≤ S := by linarith
  have h₁ := Fits.small hs (by norm_num : (0:ℝ) ≤ 16) (by linarith)
  have h₂ := Fits.small hs (by norm_num : (0:ℝ) ≤ 12) (by linarith)
  have h₃ := Fits.small hs (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)] :
    (1:ℝ) ≤ 2 + Fintype.card V)) hv
  have he : packedEnergy Unit = 12 := by norm_num [packedEnergy]
  have hc : (Fintype.card (Packed (fun _ : Unit => V)) : ℝ) = 2 + Fintype.card V := by
    simp [Packed,Fintype.card_sigma]
  rw [Real.rpow_one,he,hc]
  exact (((h₁.mul (h₁.mul ((Fits.self hs).pow 3))).mul (h₂.pow 2)).mul h₃).bound

lemma concentrate (μ : Law X) (v : X → V → ℝ) (A : M → Mat V)
    (h : 100 ≤ S) (he : 1/S ≤ ε)
    (hv : log (2 + (Fintype.card V : ℝ)) ≤ S) (ha : log (2 + (Fintype.card M : ℝ)) ≤ S)
    (hu : ∀ x, vnorm (v x) ≤ 1) (hA : ∀ m, Small (A m)) :
    ∃ ν : Law X, Change μ ν (S^8) ∧
      ∃ r : M → ℝ, 1/2 ≤ ν.prob (fun x => ∀ m, |quad (A m) (v x) - r m| ≤ ε/2) := by
  obtain ⟨ν,hν,ht,_⟩ := regularize_exact (I := Unit) (A := fun _ => V)
    μ (fun _ => v) (fun _ x _ => (hu x).trans (by norm_num)) (scale_pos h) 1
  let r (m : M) := ν.E (fun x => quad (A m) (v x))
  refine ⟨ν,hν.mono (scale_cost V h hv),r,?_⟩
  have hs : 0 < S := by linarith
  have hp : 0 < ε := (by positivity : 0 < 1/S).trans_le he
  let g := fun m x => quad (A m) (v x) - r m
  have hu' := simultaneous ν g (ε/2)
  have hh := sum_le_sum (s := univ) fun m _ =>
    ht () (A m) (hA m) (ε/2) (by positivity)
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  have hg : (∑ m, ν.prob (fun x => ε/2 < |g m x|)) ≤ 1/2 :=
    hh.trans (tail_cost h he ha)
  change 1/2 ≤ ν.prob (fun x => ∀ m, |g m x| ≤ ε/2)
  linarith only [hu',hg]

end Packing
end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleSample.Separated
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Packing

variable {Θ X M V : Type} [Fintype X] [Fintype M] [Fintype V] {S ε n : ℝ}

def Separated (v : Θ → V → ℝ) (A : M → Mat V) (ε : ℝ) (B : Finset Θ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, (∀ m, |quad (A m) (v x) - quad (A m) (v y)| ≤ ε) → x = y

lemma survivor [Nonempty X] {ν : Law X} {G : X → Prop}
    (hν : Change (Law.uniform X) ν (S^8)) (hg : 1/2 ≤ ν.prob G)
    (hu : ∀ x y, G x → G y → x = y) : (Fintype.card X : ℝ) ≤ 2 * exp (S^8) := by
  have hx : ∃ x, G x := by
    by_contra! h
    norm_num [Law.prob,h] at hg
  obtain ⟨x,hx⟩ := hx
  have hp : (Law.uniform X).prob G ≤ 1 / Fintype.card X := by
    refine ((Law.uniform X).prob_mono (Q := fun y => y = x) (fun y hy => hu _ _ hy hx)).trans_eq ?_
    simp [Law.prob,Law.uniform_apply]
  have hh := (hg.trans (hν.prob G)).trans (mul_le_mul_of_nonneg_left hp (exp_pos _).le)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hh
  linarith only [hh]

lemma log_size (hS : 100 ≤ S) (hn : 0 ≤ n) (hc : n ≤ 2 * exp (S^8)) :
    log (2+n) ≤ S^10 := by
  have hs : 2 ≤ S := by linarith
  have ht : 1 ≤ exp (S^8) := one_le_exp_iff.mpr (by positivity)
  have hh : 2 + n ≤ 4 * exp (S^8) := by linarith only [hc,ht]
  refine (log_le_log (by positivity) hh).trans ?_
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
  have h₄ := Fits.small hs (log_nonneg (by norm_num : (1:ℝ) ≤ 4))
    ((log_le_self (by norm_num)).trans (by linarith : (4:ℝ) ≤ S))
  exact (h₄.add ((Fits.self hs).pow 8)).upper (by decide)

variable {v : Θ → V → ℝ} {A : M → Mat V} {B : Finset Θ}

omit [Fintype M] in
lemma Separated.unique (hb : Separated v A ε B) (r : M → ℝ)
    (x y : B) (hx : ∀ m, |quad (A m) (v x) - r m| ≤ ε/2)
    (hy : ∀ m, |quad (A m) (v y) - r m| ≤ ε/2) : x = y := by
  refine Subtype.ext (hb _ x.property _ y.property fun m => ?_)
  refine (abs_sub_le _ (r m) _).trans ?_
  rw [abs_sub_comm (r m)]
  linarith only [hx m,hy m]

lemma Separated.bound (hb : Separated v A ε B) (hS : 100 ≤ S) (he : 1/S ≤ ε)
    (hv : log (2 + (Fintype.card V : ℝ)) ≤ S) (ha : log (2 + (Fintype.card M : ℝ)) ≤ S)
    (hu : ∀ θ, vnorm (v θ) ≤ 1) (hA : ∀ m, Small (A m)) :
    log (2 + (B.card : ℝ)) ≤ S^10 := by
  refine log_size hS (by positivity) ?_
  rcases B.eq_empty_or_nonempty with he | hne
  · rw [he,card_empty,Nat.cast_zero]
    positivity
  have hB : Nonempty B := nonempty_coe_sort.mpr hne
  obtain ⟨ν,hν,r,hg⟩ := concentrate (Law.uniform B) (fun x => v x) A hS he hv ha
    (fun x => hu x) hA
  simpa only [Fintype.card_coe] using survivor hν hg (hb.unique r)

end Packing
end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleSample.Packing
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {Θ V M : Type} [Fintype V] [Fintype M] {S ε : ℝ}

namespace Packing

variable {v : Θ → V → ℝ} {A : M → Mat V} {B : Finset Θ}

omit [Fintype M] in
lemma Separated.extend (hb : Separated v A ε B) (θ : Θ)
    (hθ : ¬∃ y ∈ B, ∀ m, |quad (A m) (v θ) - quad (A m) (v y)| ≤ ε) :
    Separated v A ε (insert θ B) := by
  intro x hx y hy h
  rcases mem_insert.mp hx with rfl|hxb <;> rcases mem_insert.mp hy with rfl|hyb
  · rfl
  · exact (hθ ⟨y,hyb,h⟩).elim
  · exact (hθ ⟨x,hxb,fun m => (abs_sub_comm _ _).trans_le (h m)⟩).elim
  exact hb x hxb y hyb h

end Packing

open Packing

theorem finite_packing (v : Θ → V → ℝ) (A : M → Mat V) (hS : 100 ≤ S) (he : 1/S ≤ ε)
    (hv : log (2 + (Fintype.card V : ℝ)) ≤ S) (ha : log (2 + (Fintype.card M : ℝ)) ≤ S)
    (hu : ∀ θ, vnorm (v θ) ≤ 1) (hA : ∀ m, Small (A m)) :
    ∃ B : Finset Θ, log (2 + (B.card : ℝ)) ≤ S^10 ∧
      ∀ θ, ∃ θ' ∈ B, ∀ m, |quad (A m) (v θ) - quad (A m) (v θ')| ≤ ε := by
  let C : Set ℕ := {n | ∃ B, Separated v A ε B ∧ B.card = n}
  have hc : C.Nonempty := ⟨0,∅,by simp [Separated],card_empty⟩
  have hb : BddAbove C := by
    refine ⟨⌈exp (S^10)⌉₊,?_⟩
    rintro _ ⟨B,hB,rfl⟩
    have hh := (log_le_iff_le_exp (by positivity)).mp (hB.bound hS he hv ha hu hA)
    exact Nat.cast_le.mp (le_trans (by linarith only [hh] : (B.card:ℝ) ≤ exp (S^10))
      (Nat.le_ceil _))
  obtain ⟨B,hB,heq⟩ := Nat.sSup_mem hc hb
  refine ⟨B,hB.bound hS he hv ha hu hA,?_⟩
  intro θ
  by_contra hθ
  have hn : θ ∉ B := by
    intro hh
    have hs : 0 < S := by linarith
    have hp : 0 ≤ ε := (by positivity : 0 ≤ 1/S).trans he
    exact hθ ⟨θ,hh,fun _ => by simpa only [sub_self,abs_zero] using hp⟩
  have hint : (insert θ B).card ≤ sSup C :=
    le_csSup hb ⟨insert θ B,hB.extend θ hθ,rfl⟩
  rw [card_insert_of_notMem hn,← heq] at hint
  omega

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleSample.Exponential
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Sampling

variable {I J : Type} [Fintype I] [Fintype J] {u S : ℝ}

lemma choose (μ : Law I) (g : I → ℝ) : ∃ i, 0 < μ i ∧ g i ≤ μ.E g := by
  let B := univ.filter fun i => 0 < μ i
  obtain ⟨x,hx⟩ := μ.exists_pos
  have hm (i : I) (hi : 0 < μ i) : i ∈ B := mem_filter.mpr ⟨mem_univ _,hi⟩
  obtain ⟨i,hi,h⟩ := exists_min_image B g ⟨x,hm x hx⟩
  exact ⟨i,(mem_filter.mp hi).2,μ.le_E_of_forall_le fun j hj => h j (hm j hj)⟩

lemma exp_moment (μ : Law I) (g : I → ℝ) (s : ℕ) :
    (μ.samples (Fin s)).E (fun a => exp (∑ l, g (a l))) =
      (μ.E (fun i => exp (g i)))^s := by
  simp only [Law.E,Law.samples_apply,exp_sum,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin s) i => μ i * exp (g i))]
  simp

lemma sample_exp [Nonempty J] (μ : Law I) (g : J → I → ℝ) (s : ℕ)
    (h : ∀ j, μ.E (fun i => exp (g j i)) ≤ exp u) :
    ∃ a : Fin s → I, (∀ l, 0 < μ (a l)) ∧
      ∀ j, (∑ l, g j (a l)) ≤ s*u + log (Fintype.card J) := by
  let p := μ.samples (Fin s)
  let F := fun (j : J) (a : Fin s → I) => exp (∑ l, g j (a l))
  have hf (j : J) : p.E (F j) ≤ exp (s*u) := by
    unfold p F
    rw [exp_moment,exp_nat_mul]
    exact pow_le_pow_left₀ (μ.E_nonneg fun _ => (exp_pos _).le) (h j) _
  obtain ⟨a,ha,he⟩ := choose p fun a => ∑ j, F j a
  refine ⟨a,?_,?_⟩
  · intro l
    have hh : ∏ l, μ (a l) ≠ 0 := ha.ne'
    exact lt_of_le_of_ne (μ.nn _) (prod_ne_zero_iff.mp hh l (mem_univ _)).symm
  intro j
  rw [Law.E_sum] at he
  have hu := he.trans (sum_le_sum fun k _ => hf k)
  rw [sum_const,card_univ,nsmul_eq_mul] at hu
  rw [← exp_le_exp,exp_add,exp_log (by positivity : 0 < (Fintype.card J:ℝ)),mul_comm]
  exact (single_le_sum (f := fun k => F k a) (fun _ _ => (exp_pos _).le) (mem_univ j)).trans hu

lemma quadratic (μ : Law I) (f : I → ℝ) (u : ℝ)
    (h : ∀ i, |f i| ≤ 1) (h₂ : ∀ i, f i ^ 2 ≤ u) (h₀ : μ.E f = 0) :
    μ.E (fun i => exp (f i)) ≤ exp u := by
  have he (i) : exp (f i) ≤ 1 + f i + u := by
    have hh := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le (h i))
    linarith only [hh,h₂ i]
  refine (μ.E_mono fun i _ => he i).trans ?_
  rw [Law.E_add,Law.E_add,Law.E_const,Law.E_const,h₀,add_zero,add_comm]
  exact add_one_le_exp _

end Sampling
end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleSample.Scalar
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Sampling

variable {I J : Type} [Fintype I] [Fintype J] {S : ℝ} {s : ℕ}

def center (μ : Law I) (S : ℝ) (f : I → ℝ) (i : I) := (f i - μ.E f)/S^4

lemma center_abs (μ : Law I) {f : I → ℝ} (hS : 100 ≤ S)
    (hf : ∀ i, |f i| ≤ S) (i : I) : |center μ S f i| ≤ 2/S^3 := by
  have hs : 0 < S := by linarith
  have hh := (μ.abs_E_le f).trans (μ.E_le_of_forall_le fun j _ => hf j)
  have hu : |f i - μ.E f| ≤ 2*S := by
    exact (abs_sub _ _).trans ((add_le_add (hf i) hh).trans_eq (two_mul _).symm)
  rw [center,abs_div,abs_of_pos (by positivity : 0 < S^4)]
  refine (div_le_div_of_nonneg_right hu (by positivity)).trans_eq ?_
  field_simp

lemma center_mgf (μ : Law I) {f : I → ℝ} (hS : 100 ≤ S) (hf : ∀ i, |f i| ≤ S) :
    μ.E (fun i => exp (center μ S f i)) ≤ exp (1/(2*S^5)) := by
  have hs : 0 < S := by linarith
  refine quadratic μ (center μ S f) _ ?_ ?_ ?_
  · intro i
    refine (center_abs μ hS hf i).trans ?_
    rw [div_le_iff₀ (by positivity),one_mul]
    exact (show 2 ≤ S by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  · intro i
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (center_abs μ hS hf i) _).trans ?_
    field_simp
    linarith
  unfold center
  simp only [div_eq_mul_inv,Law.E_mul_right,Law.E_sub,Law.E_const,sub_self,zero_mul]

lemma average_of_center {μ : Law I} {f : I → ℝ} {a : Fin s → I} (hS : 100 ≤ S)
    (hs : 0 < (s:ℝ))
    (hc : (∑ l, center μ S f (a l)) ≤ s*(1/(2*S^5)) + s*(1/(2*S^5))) :
    (∑ l, f (a l))/(s:ℝ) ≤ μ.E f + 1/S := by
  have hp : 0 < S := by linarith
  have he : s*(1/(2*S^5)) + s*(1/(2*S^5)) = ((s:ℝ)*(1/S))/S^4 := by
    field_simp
    ring
  simp only [center,← sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,he] at hc
  have hh := (div_le_div_iff_of_pos_right (by positivity : 0 < S^4)).mp hc
  rw [div_le_iff₀ hs]
  linarith only [hh]

lemma scalar [Nonempty J] (μ : Law I) (g : J → I → ℝ)
    (hS : 100 ≤ S) (hs : S^32 ≤ (s:ℝ)) (hg : ∀ j i, |g j i| ≤ S)
    (hJ : log (Fintype.card J) ≤ S^10) :
    ∃ a : Fin s → I, (∀ l, 0 < μ (a l)) ∧
      ∀ j, (∑ l, g j (a l))/(s:ℝ) ≤ μ.E (g j) + 1/S := by
  have hp : 0 < S := by linarith
  have h₁ : 2 ≤ S := by linarith
  have h₂ := Fits.small h₁ (by norm_num : (0:ℝ) ≤ 2) h₁
  have hlog : log (Fintype.card J) ≤ s*(1/(2*S^5)) := by
    refine hJ.trans ?_
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    exact (((Fits.self h₁).pow 10).mul (h₂.mul ((Fits.self h₁).pow 5))).upper (by decide) |>.trans hs
  obtain ⟨a,ha,hh⟩ := sample_exp μ (fun j => center μ S (g j)) s
    (fun j => center_mgf μ hS (hg j))
  have hs' : 0 < (s:ℝ) := (by positivity : 0 < S^32).trans_le hs
  exact ⟨a,ha,fun j => average_of_center hS hs' ((hh j).trans (add_le_add le_rfl hlog))⟩

end Sampling
end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleSample.Finite
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

namespace Sampling

variable {I : Type} [Fintype I] {s : ℕ} {d S : ℝ}

lemma compare {μ : Law I} {f g : I → ℝ} {a : Fin s → I}
    (hs : 0 < (s:ℝ)) (hd : 1/S ≤ d) (hn : 0 ≤ d)
    (hf : ∀ i, f i ≤ g i + d) (hg : ∀ i, g i ≤ f i + d)
    (ha : (∑ l, g (a l))/(s:ℝ) ≤ μ.E g + 1/S) :
    (∑ l, f (a l))/(s:ℝ) ≤ μ.E f + 4*d := by
  have hh := μ.E_mono (fun i _ => hg i)
  rw [Law.E_add,Law.E_const] at hh
  have hsum := sum_le_sum (s := univ) fun l _ => hf (a l)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  refine (div_le_div_of_nonneg_right hsum hs.le).trans ?_
  rw [add_div,mul_div_cancel_left₀ _ hs.ne']
  linarith only [ha,hh,hn,hd]

end Sampling

theorem finite_sample {Θ I V M : Type} [Fintype I] [Fintype V] [Fintype M]
    {S d ε : ℝ} {s : ℕ} (μ : Law I) (v : Θ → V → ℝ) (A : M → Mat V)
    (f : Θ → I → ℝ) (h : I → ℝ) (hS : 100 ≤ S) (hd : 1/S ≤ d) (he : 1/S ≤ ε)
    (hv : log (2 + (Fintype.card V : ℝ)) ≤ S) (ha : log (2 + (Fintype.card M : ℝ)) ≤ S)
    (hs : S^32 ≤ (s:ℝ)) (hu : ∀ θ, vnorm (v θ) ≤ 1) (hA : ∀ m, Small (A m))
    (hf : ∀ θ i, |f θ i| ≤ S) (hh : ∀ i, |h i| ≤ S)
    (hc : ∀ θ θ', (∀ m, |quad (A m) (v θ) - quad (A m) (v θ')| ≤ ε) →
      ∀ i, f θ i ≤ f θ' i + d) :
    ∃ a : Fin s → I, (∀ l, 0 < μ (a l)) ∧ (μ.E h - d ≤ (∑ l, h (a l))/(s:ℝ)) ∧
      ∀ θ, (∑ l, f θ (a l))/(s:ℝ) ≤ μ.E (f θ) + 4*d := by
  obtain ⟨B,hB,hnet⟩ := finite_packing v A hS he hv ha hu hA
  let g : Option B → I → ℝ
    | none => fun i => -h i
    | some x => f x
  have hg (j : Option B) (i : I) : |g j i| ≤ S := by
    cases j with
    | none => simpa [g] using hh i
    | some x => exact hf x i
  have hlog : log (Fintype.card (Option B)) ≤ S^10 := by
    rw [Fintype.card_option,Fintype.card_coe,Nat.cast_add,Nat.cast_one]
    exact (log_le_log (by positivity) (by linarith : (B.card : ℝ) + 1 ≤ 2 + B.card)).trans hB
  obtain ⟨a,ha',hav⟩ := Sampling.scalar μ g hS hs hg hlog
  refine ⟨a,ha',?_,?_⟩
  · have hl := hav none
    simp only [g,sum_neg_distrib,neg_div,Law.E_neg] at hl
    linarith only [hd,hl]
  intro θ
  obtain ⟨b,hb,heq⟩ := hnet θ
  have hp : 0 < S := by linarith
  have hs' : 0 < (s:ℝ) := (by positivity : 0 < S^32).trans_le hs
  exact Sampling.compare hs' hd ((by positivity : 0 ≤ 1/S).trans hd) (hc θ b heq)
    (hc b θ fun m => (abs_sub_comm _ _).trans_le (heq m)) (hav (some ⟨b,hb⟩))

end LogRank.ScaleTransfer.Coord
end
