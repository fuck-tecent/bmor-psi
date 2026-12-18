import Conjectures.LogRank.SzQuarter.Part38

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.TangentFactor.Keep
noncomputable section
namespace LogRank.TangentArity.Prune
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U : Type} [Fintype X] [Fintype U] {μ : Law X}
    {K D e C u w r d : ℝ} {j L G : ℕ}

def cut (w : ℝ) (j : ℕ) := w/(8*j)
def gap (w : ℝ) (j : ℕ) := w/(4*j)

structure Budget (K D e C u w r d : ℝ) (j L G : ℕ) : Prop where
  hk : 2 ≤ K
  hd : 1 ≤ D
  he : 0 < e
  he' : 2*e ≤ 1
  hw : 0 < w
  hw' : w ≤ 1
  hr : 0 < r
  hj : 2 ≤ j
  rank : ((cut w j)⁻¹)^2 ≤ K^D
  reg : (2+log (2+j)+log (2*(2*D))+1/e)^G ≤ log K
  prod : (2+2*D*j+(j:ℝ)+1/e+log (2/(w/16)))^L ≤ log K
  low : 2*(multiplier C (2*D*j) e)^(2*j) * (r⁻¹)^j * u + 2*(w/16)^2 ≤ (w/4)^2
  loss : K^(e/5) + K^(2*e) + log (1/gap w j) ≤ K^(3*e)
  value : d ≤ gap w j

variable {W : Fin j → Type} [∀ i, Fintype (W i)] {F : Matrix (∀ i, W i) U ℝ}

lemma choose_fields (a : X → U → ℝ)
    (h : exp (-(K^(e/5))) ≤ μ.prob (fun x => ∃ b : ∀ i, W i → ℝ,
      (∀ i, vnorm (b i) ≤ 1) ∧ w ≤ |(F *ᵥ a x) ⬝ᵥ product b|)) :
    ∃ ν : Law X, Shift μ ν (K^(e/5)) ∧ ∃ b : ∀ i, X → W i → ℝ, (∀ i, Bdd ν (b i) 1) ∧
      ∀ x, 0 < ν x → w ≤ |(F *ᵥ a x) ⬝ᵥ product (fun i => b i x)| := by
  obtain ⟨ν,hν,hb⟩ := Shift.on_set h
  have h (x : X) : ∃ b : ∀ i, W i → ℝ, 0 < ν x →
      (∀ i, vnorm (b i) ≤ 1) ∧ w ≤ |(F *ᵥ a x) ⬝ᵥ product b| := by
    by_cases hx : 0 < ν x
    · obtain ⟨b,hb⟩ := hb x hx
      exact ⟨b,fun _ => hb⟩
    exact ⟨0,fun h => False.elim (hx h)⟩
  choose b h using h
  exact ⟨ν,hν,fun i x => b x i,fun i x hx => (h x hx).1 i,fun x hx => (h x hx).2⟩

lemma Budget.keep (hm : Multi C L) (hg : Regularization G)
    (h : Budget K D e C (Fintype.card U) w r d j L G)
    (hu : (Fintype.card U:ℝ) ≤ K^D) (a : CubePower.Signal μ U)
    (hF : Small F)
    (hmarg : ∀ i (z : W i → ℝ), μ.E (fun x => vnorm (contract i z (F *ᵥ a.v x))^2) ≤
      K^(-e/10^5) * vnorm z^2)
    (hp : exp (-(K^(e/5))) ≤ μ.prob (fun x => ∃ b : ∀ i, W i → ℝ,
      (∀ i, vnorm (b i) ≤ 1) ∧ w ≤ |(F *ᵥ a.v x) ⬝ᵥ product b|)) :
    ∃ ρ : Law X, Shift μ ρ (K^(3*e)) ∧ Pair μ ρ a.v r (K^(-e/10^5)) d := by
  obtain ⟨ν,hν,b,hb,hp⟩ := choose_fields a.v hp
  have hk : 0 < K := by linarith only [h.hk]
  have hj : (2:ℝ) ≤ j := by exact_mod_cast h.hj
  have hw := h.hw
  have hc : 0 < cut w j := by unfold cut; positivity
  have hs : 0 < gap w j := by unfold gap; positivity
  let q := fun i => thin (face_small hF i) hc.le
  have hq (i : Fin j) : (Fintype.card (q i).Z:ℝ) ≤ K^(2*D) := by
    rw [two_mul, rpow_add hk]
    refine le_trans ?_ (mul_le_mul h.rank hu (Nat.cast_nonneg _) (by positivity))
    have hsize := mul_le_mul_of_nonneg_left (q i).size (sq_nonneg (cut w j)⁻¹)
    rwa [← mul_assoc,← mul_pow,inv_mul_cancel₀ hc.ne',one_pow,one_mul] at hsize
  obtain ⟨η,hη,hsig,_⟩ := hg (b := 2*e) (a := e) h.hk
    (by linarith only [h.hd] : 1 ≤ 2*D) h.he (by linarith only [h.he]) h.he'
    (by simpa only [Fintype.card_fin,show 2*e-e=e by ring] using h.reg)
    hq ν (fun i => (q i).image (b i))
    (fun i x hx => ((q i).image_bound (hb i) x hx).trans (by norm_num))
  have hy : Shift ν η (K^(2*e)) := hη
  have hb' := fun i => (hb i).shift hy
  have hr := h.hr
  let c := fun i => divide ((q i).image_bound (hb' i)) (show 0 ≤ r⁻¹ by positivity)
  have hDj : 1 ≤ 2*D*j := by nlinarith only [hj,h.hd]
  have hz := (low_product q c hm h.hk hDj h.he (by linarith only [h.he'])
    (by positivity : 0 < w/16) (by linarith only [h.hw']) (by positivity)
    h.prod hF hb' hq hsig).trans h.low
  have ha : Bdd μ a.v 1 := fun x hx => by rw [vnorm_iff zero_le_one,a.unit x hx,one_pow]
  have hsize : w/4 + j * cut w j + j * (gap w j + gap w j) < w := by
    have hj' : (0:ℝ) < j := by linarith only [hj]
    unfold cut gap
    field_simp
    linarith
  obtain ⟨i,ρ,hρ,ht⟩ := choose_factor q c hs hF ((ha.shift hν).shift hy)
    hb' hw.le hsize hz (fun x hx => hp x (hy.support hx))
  refine ⟨ρ, (hν.trans hy).step hρ h.loss,extract (q i) (c i) (face_small hF i) hr
    (by positivity) h.value hρ (hb' i) ?_ ht⟩
  exact fun z => by simpa only [face_test] using hmarg i z

end LogRank.TangentArity.Prune
end

-- LogRank.TangentFactor.Power
noncomputable section
namespace LogRank.TangentArity.Prune
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

variable {m u M : ℝ} {A j : ℕ}

def overlap (m : ℝ) (j A : ℕ) := 1/m^(j^A)
def width (u m : ℝ) (j A : ℕ) := u^(1/(j:ℝ)) * m^(j^A)

lemma jump (hj : 2 ≤ j) (A : ℕ) : 8*(j^A+1) ≤ j^(A+4) := by
  have h : 1 ≤ j^A := one_le_pow₀ (by omega)
  have hg : 16 ≤ j^4 := (show 16 ≤ 2^4 by decide).trans (Nat.pow_le_pow_left hj 4)
  rw [pow_add]
  exact le_trans (by omega : 8*(j^A+1) ≤ j^A*16) (Nat.mul_le_mul_left _ hg)

lemma power_loss (hj : 2 ≤ j) (hm : 16*j ≤ m) :
    overlap m j (A+4) ≤ gap (overlap m j A) j := by
  have ht : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hm' : 1 ≤ m := by linarith
  unfold gap overlap
  rw [div_div]
  exact one_div_le_one_div_of_le (by positivity)
    ((mul_le_mul_of_nonneg_left (by linarith : 4*j ≤ m)
      (pow_nonneg (by linarith) _)).trans
      ((pow_succ _ _).ge.trans (pow_le_pow_right₀ hm' (by have := jump hj A; omega))))

lemma width_pow (hj : 2 ≤ j) (hu : 0 < u) :
    width u m j A ^ j = u * m^(j^A*j) := by
  have ht : (2:ℝ) ≤ j := by exact_mod_cast hj
  have ht' : (j:ℝ) ≠ 0 := by linarith
  rw [width,mul_pow,← rpow_mul_natCast hu.le,one_div,inv_mul_cancel₀ ht',rpow_one,← pow_mul]

lemma power_low (hj : 2 ≤ j) (hm : 16*j ≤ m) (hu : 0 < u)
    (hM : 0 ≤ M) (hm' : M ≤ m) :
    2*M^(2*j) * ((width u m j (A+4))⁻¹)^j * u + 2*(overlap m j A/16)^2 ≤
      (overlap m j A/4)^2 := by
  have ht : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hp : 1 ≤ m := by linarith only [ht,hm]
  have hq : 0 < m := by linarith only [hp]
  have hn : 2*j + j^A*2 + 2 ≤ j^(A+4)*j := by
    have h₁ := jump hj A
    have h₂ := Nat.mul_le_mul_right j h₁
    rw [Nat.mul_assoc, Nat.add_mul, one_mul] at h₂
    have hh := Nat.mul_le_mul_left (j^A) hj
    omega
  have ha : 16^2 * M^(2*j) * m^(j^A*2) ≤ m^(j^(A+4)*j) := by
    refine le_trans ?_ (pow_le_pow_right₀ hp hn)
    rw [pow_add,pow_add,mul_comm (_ * _) (m^2),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (pow_le_pow_left₀ (by norm_num) (by linarith only [ht,hm]) _)
      (pow_le_pow_left₀ hM hm' _) (by positivity) (by positivity)) (by positivity)
  have h : M^(2*j) * ((width u m j (A+4))⁻¹)^j * u ≤ (overlap m j A/16)^2 := by
    rw [inv_pow,width_pow hj hu,overlap]
    rw [pow_mul m (j^A) 2] at ha
    field_simp
    linarith only [ha]
  linarith only [h,sq_nonneg (overlap m j A)]

end LogRank.TangentArity.Prune
end

-- LogRank.TangentFactor.Growth
noncomputable section
namespace LogRank.TangentArity.Prune
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

structure Param (B : ℕ) where
  D : ℝ
  e : ℝ
  m : ℕ
  j : ℕ
  hd : 1 ≤ D
  he : 0 < e
  he' : e ≤ 1/10
  hj : 2 ≤ j
  hj' : (j:ℝ) ≤ (2+D/e)^B

variable {B : ℕ}

namespace Param
variable (p : Param B)

def R := 2+p.D/p.e
def T := p.R + log p.m
def needM (C : ℝ) := 16*p.j + C*(2*p.D*p.j+1)*(1/p.e)
def Z (A : ℕ) := 8*p.j + (p.j:ℝ)^A*log p.m
def needK (A L G : ℕ) :=
  (2 + (2+p.j) + 2*(2*p.D) + 1/p.e)^G +
    (2+2*p.D*p.j+(p.j:ℝ)+1/p.e+(32+(p.j:ℝ)^A*log p.m))^L +
    (4+2*p.Z A)*(1/p.e)

lemma d0 : 0 < p.D := zero_lt_one.trans_le p.hd
lemma j2 : (2:ℝ) ≤ p.j := by exact_mod_cast p.hj
lemma ed : p.e ≤ p.D := by linarith only [p.he',p.hd]
lemma R2 : 2 ≤ p.R := le_add_of_nonneg_right (div_nonneg p.d0.le p.he.le)
lemma RT : p.R ≤ p.T := le_add_of_nonneg_right (log_natCast_nonneg _)
lemma T2 : 2 ≤ p.T := p.R2.trans p.RT
lemma dR : p.D ≤ p.R :=
  (le_div_self p.d0.le p.he (by linarith only [p.he'])).trans
    (le_add_of_nonneg_left (by norm_num))
lemma eR : 1/p.e ≤ p.R :=
  (div_le_div_of_nonneg_right p.hd p.he.le).trans (le_add_of_nonneg_left (by norm_num))

end Param

structure Scale (B : ℕ) where
  x : Param B → ℝ
  ge : ∀ p, 2 ≤ x p

def lowScale (B : ℕ) : Scale B := ⟨Param.R,Param.R2⟩
def bigScale (B : ℕ) : Scale B := ⟨Param.T,Param.T2⟩
lemma Scale.one (w : Scale B) (p : Param B) : 1 ≤ w.x p := by linarith only [w.ge p]

structure Poly (w : Scale B) (f : Param B → ℝ) : Prop where
  nn : ∀ p, 0 ≤ f p
  bound : ∃ n : ℕ, ∀ p, f p ≤ w.x p ^ n

namespace Poly
variable {w : Scale B} {f g : Param B → ℝ}

lemma c (w : Scale B) {a : ℝ} (ha : 0 ≤ a) : Poly w (fun _ => a) := by
  refine ⟨fun _ => ha,⌈a⌉₊,fun p => (Nat.le_ceil a).trans ?_⟩
  have h : (⌈a⌉₊:ℝ) ≤ (2:ℝ)^⌈a⌉₊ := by exact_mod_cast Nat.lt_two_pow_self.le
  exact h.trans (pow_le_pow_left₀ (by norm_num) (w.ge p) _)

lemma add (h : Poly w f) (h' : Poly w g) : Poly w (fun p => f p + g p) := by
  obtain ⟨n,hn⟩ := h.bound
  obtain ⟨m,hm⟩ := h'.bound
  refine ⟨fun p => add_nonneg (h.nn p) (h'.nn p),n+m+1,fun p => ?_⟩
  have h₁ := (hn p).trans (pow_le_pow_right₀ (w.one p) (Nat.le_add_right n m))
  have h₂ := (hm p).trans (pow_le_pow_right₀ (w.one p) (Nat.le_add_left m n))
  rw [pow_succ]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (w.ge p)
    (pow_nonneg (zero_le_one.trans (w.one p)) (n+m))]

lemma mul (h : Poly w f) (h' : Poly w g) : Poly w (fun p => f p * g p) := by
  obtain ⟨n,hn⟩ := h.bound
  obtain ⟨m,hm⟩ := h'.bound
  refine ⟨fun p => mul_nonneg (h.nn p) (h'.nn p),n+m,fun p => ?_⟩
  rw [pow_add]
  exact mul_le_mul (hn p) (hm p) (h'.nn p) (pow_nonneg (zero_le_one.trans (w.one p)) _)

lemma pow (h : Poly w f) (n : ℕ) : Poly w (fun p => f p ^ n) := by
  obtain ⟨m,hm⟩ := h.bound
  refine ⟨fun p => pow_nonneg (h.nn p) _,m*n,fun p => ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (h.nn p) (hm p) n

lemma big (h : Poly (lowScale B) f) : Poly (bigScale B) f := by
  obtain ⟨n,hn⟩ := h.bound
  exact ⟨h.nn,n,fun p => (hn p).trans (pow_le_pow_left₀
    (by linarith only [p.R2] : 0 ≤ p.R) p.RT _)⟩

lemma dim : Poly (lowScale B) (fun p => p.D) :=
  ⟨fun p => p.d0.le,1,fun p => p.dR.trans_eq (pow_one _).symm⟩
lemma reciprocal : Poly (lowScale B) (fun p => 1/p.e) :=
  ⟨fun p => one_div_nonneg.mpr p.he.le,1,fun p => p.eR.trans_eq (pow_one _).symm⟩
lemma arity : Poly (lowScale B) (fun p => (p.j:ℝ)) :=
  ⟨fun _ => Nat.cast_nonneg _,B,fun p => p.hj'⟩
lemma degree : Poly (bigScale B) (fun p => log p.m) :=
  ⟨fun _ => log_natCast_nonneg _,1,fun p =>
    (le_add_of_nonneg_left (by linarith only [p.R2] : 0 ≤ p.R)).trans_eq (pow_one _).symm⟩

lemma needM {C : ℝ} (hC : 0 ≤ C) : Poly (lowScale B) (fun p => p.needM C) := by
  have two := c (lowScale B) (by norm_num : (0:ℝ) ≤ 2)
  have t := ((two.mul dim).mul arity).add (c _ zero_le_one)
  exact ((c _ (by norm_num : (0:ℝ) ≤ 16)).mul arity).add (((c _ hC).mul t).mul reciprocal)

lemma needK (A L G : ℕ) : Poly (bigScale B) (fun p => p.needK A L G) := by
  have two := c (bigScale B) (by norm_num : (0:ℝ) ≤ 2)
  have j := arity.big (B := B)
  have r := reciprocal.big (B := B)
  have u := two.mul dim.big
  have a := (((two.add (two.add j)).add (two.mul u)).add r).pow G
  have t := (j.pow A).mul degree
  have b := ((((two.add (u.mul j)).add j).add r).add
    ((c _ (by norm_num : (0:ℝ) ≤ 32)).add t)).pow L
  have z := ((c _ (by norm_num : (0:ℝ) ≤ 8)).mul j).add t
  exact (a.add b).add (((c _ (by norm_num : (0:ℝ) ≤ 4)).add (two.mul z)).mul r)

end Poly

end LogRank.TangentArity.Prune
end

-- LogRank.TangentFactor.Costs
noncomputable section
namespace LogRank.TangentArity.Prune.Param
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

variable {B L G A : ℕ} {C K : ℝ} {p : Param B}

lemma m_lower (hC : 0 ≤ C) (hm : p.needM C ≤ log p.m) :
    16*p.j ≤ (p.m:ℝ) ∧ multiplier C (2*p.D*p.j) p.e ≤ p.m := by
  have hd := p.d0
  have he := p.he
  have hp : 0 ≤ C*(2*p.D*p.j+1)*(1/p.e) := by positivity
  unfold needM at hm
  have ht := (le_add_of_nonneg_right hp).trans hm
  have hl : 0 < (p.m:ℝ) := by
    by_contra! hn
    have hz := le_antisymm hn (Nat.cast_nonneg _)
    rw [hz,log_zero] at ht
    linarith only [ht,p.j2]
  refine ⟨ht.trans (log_le_self hl.le),?_⟩
  unfold multiplier
  rw [← le_log_iff_exp_le hl]
  exact (show C*(2*p.D*p.j+1)/p.e = C*(2*p.D*p.j+1)*(1/p.e) by ring).trans_le
    ((le_add_of_nonneg_left (by positivity)).trans hm)

lemma log_precision (A : ℕ) (hm : 0 < (p.m:ℝ)) :
    log (2/(overlap p.m p.j A/16)) ≤ 32+(p.j:ℝ)^A*log p.m := by
  rw [show 2/(overlap p.m p.j A/16) = 32*(p.m:ℝ)^(p.j^A) by unfold overlap; field_simp; ring,
    log_mul (by norm_num) (by positivity),log_pow,Nat.cast_pow]
  gcongr
  exact log_le_self (by norm_num)

lemma z_nonneg (p : Param B) (A : ℕ) : 0 ≤ p.Z A := by
  have := log_natCast_nonneg p.m
  unfold Z
  positivity

lemma z_upper (A : ℕ) (hm : 0 < (p.m:ℝ)) :
    log (cut (overlap p.m p.j A) p.j)⁻¹ ≤ p.Z A ∧
      log (1/gap (overlap p.m p.j A) p.j) ≤ p.Z A := by
  have hj : (0:ℝ) < p.j := by linarith only [p.j2]
  have ht (a : ℝ) (ha : 0 < a) (ha' : a ≤ 8) :
      log ((overlap p.m p.j A/(a*p.j))⁻¹) ≤ p.Z A := by
    rw [show (overlap p.m p.j A/(a*p.j))⁻¹ = a*p.j*(p.m:ℝ)^(p.j^A) by
      unfold overlap; field_simp,log_mul (by positivity) (by positivity),log_pow,Nat.cast_pow]
    exact add_le_add ((log_le_self (by positivity)).trans
      (mul_le_mul_of_nonneg_right ha' hj.le)) le_rfl
  exact ⟨ht 8 (by norm_num) le_rfl,by rw [one_div]; exact ht 4 (by norm_num) (by norm_num)⟩

lemma exp_room (hk : 2 ≤ K) (hn : (4+2*p.Z A)*(1/p.e) ≤ log K) :
    2*p.Z A ≤ log K*p.D ∧ 4 ≤ K^p.e ∧ p.Z A ≤ K^p.e := by
  have hz := p.z_nonneg A
  have he := p.he
  rw [← mul_div_assoc,mul_one,div_le_iff₀ he] at hn
  have hh := hn.trans (mul_le_mul_of_nonneg_left p.ed (log_nonneg (by linarith only [hk])))
  rw [rpow_def_of_pos (by linarith only [hk] : 0 < K)]
  have hexp := Real.add_one_le_exp (log K*p.e)
  exact ⟨by linarith only [hh],by linarith only [hexp,hn,hz],by linarith only [hexp,hn,hz]⟩

lemma rank_cost (hk : 2 ≤ K) (hm : 0 < (p.m:ℝ))
    (hn : (4+2*p.Z A)*(1/p.e) ≤ log K) :
    ((cut (overlap p.m p.j A) p.j)⁻¹)^2 ≤ K^p.D := by
  have hj : (0:ℝ) < p.j := by linarith only [p.j2]
  have hpos : 0 < cut (overlap p.m p.j A) p.j := by unfold cut overlap; positivity
  rw [rpow_def_of_pos (by linarith only [hk] : 0 < K),← log_le_iff_le_exp (by positivity),
    log_pow,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left (z_upper A hm).1 (by norm_num)).trans (exp_room hk hn).1

lemma loss_cost (hk : 2 ≤ K) (hm : 0 < (p.m:ℝ))
    (hn : (4+2*p.Z A)*(1/p.e) ≤ log K) :
    K^(p.e/5) + K^(2*p.e) + log (1/gap (overlap p.m p.j A) p.j) ≤ K^(3*p.e) := by
  have hk1 : 1 ≤ K := by linarith only [hk]
  have hk0 : 0 < K := by linarith only [hk]
  obtain ⟨_,h4,hz⟩ := exp_room hk hn
  have h₁ : K^(p.e/5) ≤ K^(2*p.e) :=
    rpow_le_rpow_of_exponent_le hk1 (by linarith only [p.he])
  have h₂ : log (1/gap (overlap p.m p.j A) p.j) ≤ K^(2*p.e) :=
    ((z_upper A hm).2.trans hz).trans
      (rpow_le_rpow_of_exponent_le hk1 (by linarith only [p.he]))
  rw [show 3*p.e = 2*p.e + p.e by ring,rpow_add hk0]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ K^(2*p.e)),
    (by positivity : 0 ≤ K^(2*p.e))]

end LogRank.TangentArity.Prune.Param

namespace LogRank.TangentArity.Prune.Param
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

variable {B L G A : ℕ} {C K u : ℝ} {p : Param B}

lemma budget (hC : 0 ≤ C) (hk : 2 ≤ K) (hu : 0 < u)
    (hm : p.needM C ≤ log p.m) (hn : p.needK A L G ≤ log K) :
    Budget K p.D p.e C u (overlap p.m p.j A) (width u p.m p.j (A+4))
      (overlap p.m p.j (A+4)) p.j L G := by
  have hd := p.d0
  have he := p.he
  have hj := p.j2
  have hlog := log_natCast_nonneg p.m
  obtain ⟨hm₀,hm₁⟩ := m_lower hC hm
  have hm1 : 1 ≤ (p.m:ℝ) := by linarith only [hm₀,hj]
  have hmp : 0 < (p.m:ℝ) := zero_lt_one.trans_le hm1
  have hZ := p.z_nonneg A
  unfold needK at hn
  have hg : (2 + (2+p.j) + 2*(2*p.D) + 1/p.e)^G ≤ log K :=
    (le_add_of_nonneg_right (by positivity : 0 ≤
      (2+2*p.D*p.j+(p.j:ℝ)+1/p.e+(32+(p.j:ℝ)^A*log p.m))^L)).trans
      ((le_add_of_nonneg_right (by positivity)).trans hn)
  have hl : (2+2*p.D*p.j+(p.j:ℝ)+1/p.e+(32+(p.j:ℝ)^A*log p.m))^L ≤ log K :=
    (le_add_of_nonneg_left (by positivity : 0 ≤
      (2 + (2+p.j) + 2*(2*p.D) + 1/p.e)^G)).trans
      ((le_add_of_nonneg_right (by positivity)).trans hn)
  have hq : (4+2*p.Z A)*(1/p.e) ≤ log K :=
    (le_add_of_nonneg_left (by positivity)).trans hn
  have hw : overlap p.m p.j A ≤ 1 :=
    one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hm1) |>.trans (by norm_num)
  have hw0 : 0 < overlap p.m p.j A := by unfold overlap; positivity
  refine ⟨hk,p.hd,he,by linarith only [p.he'],hw0,hw,by unfold width; positivity,
    p.hj,rank_cost hk hmp hq,?_,?_,power_low p.hj hm₀ hu (exp_pos _).le hm₁,
    loss_cost hk hmp hq,power_loss p.hj hm₀⟩
  · have h₁ := log_nonneg (by linarith only [hj] : (1:ℝ) ≤ 2+p.j)
    have h₂ := log_nonneg (by linarith only [p.hd] : (1:ℝ) ≤ 2*(2*p.D))
    refine (pow_le_pow_left₀ (by positivity) ?_ G).trans hg
    linarith only [log_le_self (by positivity : (0:ℝ) ≤ 2+p.j),
      log_le_self (by positivity : (0:ℝ) ≤ 2*(2*p.D))]
  · have ht := log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith only [hw] :
      (1:ℝ) ≤ 2/(overlap p.m p.j A/16))
    exact (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
      (log_precision A hmp)) L).trans hl

end LogRank.TangentArity.Prune.Param
end

-- LogRank.TangentFactor.Main
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

open Prune

theorem small_of_inverse {B H A : ℕ} (_hb : 1 ≤ B) (_hh : 1 ≤ H) (_ha : 1 ≤ A)
    (h : Inverse B H A) :
    ∃ H' A' : ℕ, H ≤ H' ∧ A ≤ A' ∧ SmallInverse B H' A' := by
  obtain ⟨_,C,L,_,_,hC,_,_,_,_,_,hmulti⟩ := ScaleCuts.all_estimates
  obtain ⟨G,hreg⟩ := ScaleTransfer.regularization
  obtain ⟨n,hn⟩ := (Prune.Poly.needM (B := B) (zero_le_one.trans hC)).bound
  obtain ⟨t,ht⟩ := (Prune.Poly.needK (B := B) A L G).bound
  let H' := H+n+t
  have hh : H ≤ H' := by unfold H'; omega
  refine ⟨H',A+4,hh,by omega,?_⟩
  intro X U _ _ _ μ a K D e m hk hd he he' hm hK hmin hmax hiso hscalar hgap
  have h₁ : 1 ≤ 2+D/e := by
    have h0 : 0 ≤ D/e := div_nonneg (zero_le_one.trans hd) he.le
    linarith
  have h₂ : 2+D/e ≤ 2+D/e+log (2+log K) :=
    le_add_of_nonneg_right (log_nonneg (by linarith only [log_nonneg (by linarith : 1 ≤ K)]))
  have h₃ : 1 ≤ 2+D/e+log (m:ℝ) := h₁.trans (le_add_of_nonneg_right (log_natCast_nonneg _))
  obtain ⟨j,W,hW,F,hj,hj',_,hF,hg,hp⟩ := h a hk hd he he'
    ((pow_le_pow_right₀ (h₁.trans h₂) hh).trans hm)
    ((pow_le_pow_right₀ h₃ hh).trans hK) hmin hmax hiso hscalar hgap
  let p : Prune.Param B := ⟨D,e,m,j,hd,he,he',hj,hj'⟩
  have hpM : p.needM C ≤ log p.m := (hn p).trans
    ((pow_le_pow_left₀ (zero_le_one.trans h₁) h₂ _).trans
      ((pow_le_pow_right₀ (h₁.trans h₂) (show n ≤ H' by unfold H'; omega)).trans hm))
  have hpK : p.needK A L G ≤ log K := (ht p).trans
    ((pow_le_pow_right₀ h₃ (show t ≤ H' by unfold H'; omega)).trans hK)
  have hk0 : 0 < K := by linarith only [hk]
  have hu : 0 < (Fintype.card U:ℝ) := lt_of_lt_of_le (by positivity) hmin
  have hc := Prune.Param.budget (zero_le_one.trans hC) hk hu hpM hpK
  obtain ⟨ρ,hρ,hpair⟩ := hc.keep hmulti hreg hmax a hF hg hp
  exact ⟨ρ,hρ.change,j,hj,hj',hpair⟩

end LogRank.TangentArity
end

-- LogRank.TangentChoice.Pair
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy SongZhang SongZhang.Gram Real Finset

variable {B H H' A A' : ℕ}

theorem Inverse.weaken (h : Inverse B H A) (hh : H ≤ H') (ha : A ≤ A') :
    Inverse B H' A' := by
  intro X U _ _ _ μ a K D e m hk hd he he' hm hK hmin hmax hiso hs hg
  have h₀ : 1 ≤ 2+D/e := by
    have hr : 0 ≤ D/e := div_nonneg (zero_le_one.trans hd) he.le
    linarith only [hr]
  have h₁ : 1 ≤ 2+D/e+log (2+log K) :=
    h₀.trans (le_add_of_nonneg_right (log_nonneg
      (by linarith only [log_nonneg (by linarith only [hk] : 1 ≤ K)])))
  have h₂ : 1 ≤ 2+D/e+log (m:ℝ) :=
    h₀.trans (le_add_of_nonneg_right (log_natCast_nonneg _))
  have hm' : (1:ℝ) ≤ m := (one_le_pow₀ h₁).trans (hm.trans (log_le_self (by positivity)))
  obtain ⟨q,W,f,F,hq,hq',hw,hf,hu,hhit⟩ := h a hk hd he he'
    ((pow_le_pow_right₀ h₁ hh).trans hm) ((pow_le_pow_right₀ h₂ hh).trans hK)
    hmin hmax hiso hs hg
  refine ⟨q,W,f,F,hq,hq',hw,hf,hu,hhit.trans ?_⟩
  apply μ.prob_mono
  intro x hx
  obtain ⟨b,hb,ht⟩ := hx
  exact ⟨b,hb,(one_div_le_one_div_of_le
    (pow_pos (zero_lt_one.trans_le hm') _)
    (pow_le_pow_right₀ hm' (Nat.pow_le_pow_right (by omega) ha))).trans ht⟩

theorem pair_of_inverse (hb : 1 ≤ B) (hh : 1 ≤ H) (ha : 1 ≤ A) (h : Inverse B H A) :
    ∃ B H A : ℕ, 1 ≤ B ∧ 1 ≤ H ∧ 1 ≤ A ∧ Inverse B H A ∧ SmallInverse B H A := by
  obtain ⟨H',A',hh',ha',hs⟩ := small_of_inverse hb hh ha h
  exact ⟨B,H',A',hb,hh.trans hh',ha.trans ha',h.weaken hh' ha',hs⟩

end LogRank.TangentArity
end

-- LogRank.TangentFinish.Inverse
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

lemma deficit_le (u : Signal μ I) (n t : ℕ) (ht : t ≤ n) :
    E u t ≤ t * u.II (u.copies (n-1)) := by
  induction t with
  | zero => simp [E_zero]
  | succ t ih =>
    have hm := E_mono u (show t ≤ n-1 by omega)
    simp only [E_increment] at hm
    rw [Nat.cast_succ]
    linarith only [hm,ih (by omega),E_increment u t]

lemma initial (hn : 1 < n) (hg : 1.30*log (n:ℝ) < u.H - (u.copies n).H/n) :
    1.3*log (n:ℝ) ≤ u.II (u.copies (n-1)) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hh := deficit_le u n n le_rfl
  rw [E] at hh
  have hp := mul_lt_mul_of_pos_right hg hn'
  rw [sub_mul,div_mul_cancel₀ _ hn'.ne'] at hp
  apply le_of_mul_le_mul_right _ hn'
  linarith only [hp,hh]

variable {B H : ℕ}

set_option maxHeartbeats 900000 in
theorem inverse_of_choice (h : RightBound)
    (hop : Operator C L) (hm : Multi C L) (hreg : Regularization Lr)
    (hc : Choice C L Lr B A H) : Inverse B H A := by
  intro X' I' _ _ _ ν a K R e n' hK hD he he' hn hk hd hd' hu hs hg
  obtain ⟨hn',hl,N,J,hN,hf,ht⟩ := hc I' hK hD he he' hn hk hd hd'
  have hn₁ : (1:ℝ) ≤ n' := by exact_mod_cast hn'.le
  have h₁ : (1:ℝ) ≤ (n':ℝ)^((2+R/e)^B) := one_le_rpow hn₁
    (by have : 0 < R := zero_lt_one.trans_le hD; positivity)
  have hn₂ : 1 ≤ ⌈(n':ℝ)^((2+R/e)^B)⌉₊ := by exact_mod_cast h₁.trans (Nat.le_ceil _)
  have ha := first_copy (hs 1 le_rfl (by omega))
  have hp := hf.scope ha
  obtain ⟨t,ht',j,hj,hj',m',hm',hm'',hf'⟩ :=
    signal_failure a hn' hl (initial hn' hg) hN (fun t ht =>
      hp.information (by exact_mod_cast (show t+1 ≤ _ from ht)))
  obtain ⟨w,hb,p',Z',hp',v,hw⟩ := ht t ht' j hj hj' m' hm' hm''
  by_contra hno
  exact hf' (recurrence_step h v hop hm hreg hu (scalar_rebase ha)
    (scalar_rebase (hs m' hm' (by omega))) (failure hno (by linarith only [hK]) hp' hb)
    (w.scope ha) hw)

theorem inverse_of_right (h : RightBound) :
    ∃ B H A : ℕ, 1 ≤ B ∧ 1 ≤ H ∧ 1 ≤ A ∧ Inverse B H A ∧ SmallInverse B H A := by
  obtain ⟨_,C,L,_,_,hC,_,_,_,hop,_,hm⟩ := ScaleCuts.all_estimates
  obtain ⟨Lr,hreg⟩ := ScaleTransfer.regularization
  obtain ⟨B,H,A,hB,hH,hA,hc⟩ := choices C L Lr hC
  exact pair_of_inverse hB hH hA (inverse_of_choice h hop hm hreg hc)
end LogRank.TangentArity.Cut
end

-- LogRank.TangentFinish.Tests
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

open Transport

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    {f : (A → I) → ℂ} {H B : ℝ}

def Tests (f : (A → I) → ℂ) (H B : ℝ) : Prop := Pure f H ∧ JetBound f H B

omit [DecidableEq I] in
lemma word_norm (x : Ball I) :
    cnorm (Transport.word (A:=A) x.val) ≤ 1 := by
  apply (cnorm_iff zero_le_one).mpr
  simp only [Transport.word,norm_prod,← prod_pow]
  rw [← Fintype.prod_sum (fun (_ : A) i => ‖x.val i‖^2)]
  simp only [prod_const,← cnorm_sq,one_pow]
  exact pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (cnorm_nn _) x.property)

lemma jet_norm (f : (A → I) → ℂ) (T : Finset A) (x : Ball I) :
    cnorm (jet f T x.val) ≤ cnorm f := by
  apply cnorm_dual_bound
  intro g hg
  let v := Coord.pair g (Transport.word (A := ↥Tᶜ) x.val)
  have hv : cnorm (v ∘ (cutWords I T)) ≤ 1 := by
    have he : cnorm (v ∘ (cutWords I T)) = cnorm v := by
      rw [cnorm,cnorm]
      exact congrArg sqrt (Fintype.sum_equiv (cutWords I T) _ _ fun _ => rfl)
    rw [he]
    unfold v
    rw [cnorm_pair]
    exact (mul_le_of_le_one_right (cnorm_nn _) (word_norm (A := ↥Tᶜ) x)).trans hg
  have he : jet f T x.val ⬝ᵥ g = f ⬝ᵥ (v ∘ (cutWords I T)) := by
    rw [Transport.jet,part_test,dotProduct]
    refine sum_congr rfl fun a _ => ?_
    change f a * (∏ i ∈ Tᶜ, x.val (a i)) * g (Transport.trim T a) =
      f a * (g (Transport.trim T a) * ∏ i : ↥Tᶜ, x.val (a i))
    rw [prod_coe_sort Tᶜ (fun i => x.val (a i))]
    ring
  rw [he]
  exact (cs _ _).trans (mul_le_of_le_one_right (cnorm_nn _) hv)

lemma Tests.unit (hf : cnorm f ≤ 1) (hh : 1 ≤ H) (hb : 1 ≤ B) : Tests f H B := by
  constructor
  · intro x
    change ‖f ⬝ᵥ Transport.word x.val‖ ≤ H
    apply (cs _ _).trans
    exact (mul_le_of_le_one_right (cnorm_nn _) (word_norm (A := A) x)).trans (hf.trans hh)
  · intro T _ x
    exact (jet_norm f T x).trans (hf.trans (hh.trans
      (le_mul_of_one_le_right (zero_le_one.trans hh) (one_le_pow₀ hb))))
end LogRank.TangentArity.Cut
end

-- LogRank.TangentFinish.Add
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

open Transport

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    {f : (A → I) → ℂ} {H B : ℝ}

variable {J : Type} [Fintype J] {g : J → (A → I) → ℂ} {K : ℝ}

lemma Tests.mono (h : Tests f H B) (hk : H ≤ K) (hb : 0 ≤ B) :
    Tests f K B :=
  ⟨fun x => (h.1 x).trans hk,fun T ht x =>
    (h.2 T ht x).trans (mul_le_mul_of_nonneg_right hk (by positivity))⟩

lemma Tests.scale (h : Tests f H B) {c : ℂ} (hc : ‖c‖ = 1) :
    Tests (c • f) H B := by
  constructor
  · intro x
    change ‖(c • f) ⬝ᵥ Transport.word x.val‖ ≤ _
    rw [smul_dotProduct,smul_eq_mul,norm_mul,hc,one_mul]
    exact h.1 x
  · intro T ht x
    have he : Transport.jet (c • f) T x.val = c • Transport.jet f T x.val := by
      funext b
      simp only [Transport.jet,Transport.part,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      refine sum_congr rfl fun a _ => ?_
      split <;> simp only [mul_assoc,mul_zero]
    rw [he,cnorm_smul,hc,one_mul]
    exact h.2 T ht x

lemma Tests.sum (hg : ∀ i, Tests (g i) H B) :
    Tests (∑ i, g i) (Fintype.card J * H) B := by
  constructor
  · intro x
    change ‖(∑ i, g i) ⬝ᵥ Transport.word x.val‖ ≤ _
    rw [sum_dotProduct]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (s:=univ) (fun i _ => (hg i).1 x)).trans
    simp only [sum_const,card_univ,nsmul_eq_mul,le_refl]
  · intro T ht x
    have he : Transport.jet (∑ i, g i) T x.val = ∑ i, Transport.jet (g i) T x.val := by
      funext b
      simp only [Transport.jet,Transport.part,Finset.sum_apply,Finset.sum_mul]
      rw [sum_comm (s:=univ) (t:=univ) (f:=fun i a =>
        if b = Transport.trim T a then g i a * ∏ j ∈ Tᶜ, x.val (a j) else 0)]
      refine sum_congr rfl fun a _ => ?_
      split <;> simp only [Finset.sum_const_zero]
    rw [he]
    apply (cnorm_sum _ _).trans
    apply (sum_le_sum (s:=univ) (fun i _ => (hg i).2 T ht x)).trans
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_assoc,le_refl]
end LogRank.TangentArity.Cut
end

-- LogRank.TangentFinish.Phase
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

def inserted (u : Signal μ I) (m : ℕ) (D S : ℝ) (p : ℕ)
    (G : Measurement Bool I) (z : ℂ) (x y : X) :=
  insertMap 1 (pin u m D S) (extend (Fin m → I) G) score (penalty (log (S^p))) z *ᵥ
    Coord.lift (prodVec (u.v x) ((u.copies m).v y))

def repack (m : ℕ) (w : I × (Fin m → I) → ℂ) :=
  fun a => w ((pack I (Fin m)).symm a)

omit [DecidableEq I] in
lemma norm_repack (w : I × (Fin m → I) → ℂ) : cnorm (repack m w) = cnorm w := by
  rw [cnorm,cnorm]
  exact congrArg sqrt (Fintype.sum_equiv (pack I (Fin m)).symm _ _ (fun _ => rfl))

def phaseWeight (z : ℂ) (c d : ℝ) :=
  Complex.exp (z * c) * Complex.exp (z * d) / (exp c : ℂ)

lemma phase_norm {z : ℂ} (hz : z.re = 1) (c d : ℝ) :
    ‖phaseWeight z c d‖ = exp d := by
  rw [phaseWeight,norm_div,norm_mul,Complex.norm_exp,Complex.norm_exp,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hz,one_mul,mul_zero,sub_zero]
  exact mul_div_cancel_left₀ _ (exp_pos c).ne'

def wave (u : Signal μ I) (m : ℕ) (S : ℝ) (p : ℕ) (G : Measurement Bool I)
    (z : ℂ) (x y : X) {U : ℝ} (l : Outcome U) (b : Bool) :=
  phaseWeight z (score l) (penalty (log (S^p)) b) •
    Coord.lift (component u m l y (G.F b) *ᵥ u.v x)

lemma split_weight (z : ℂ) (c d : ℝ) {J : Type} (v : J → ℝ) :
    phaseWeight z c d • Coord.lift (exp c • v) =
      Complex.exp (z * c) • Complex.exp (z * d) • Coord.lift v := by
  funext i
  simp only [phaseWeight,Pi.smul_apply,smul_eq_mul,Coord.lift,Complex.ofReal_mul]
  rw [← mul_assoc,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (exp_pos _).ne'),mul_assoc]
end LogRank.TangentArity.Cut
end

-- LogRank.TangentFinish.Expansion
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

lemma double_rotation {J T V : Type} [Fintype J] [Fintype T] [Fintype V] [DecidableEq V]
    (F : Measurement J V) (G : Measurement T V)
    (c : J → ℝ) (d : T → ℝ) (z : ℂ) (v : V → ℝ) :
    insertMap 1 F G c d z *ᵥ Coord.lift v =
      ∑ j, ∑ b, Complex.exp (z * c j) • Complex.exp (z * d b) •
        Coord.lift (F.F j *ᵥ (G.F b *ᵥ v)) := by
  rw [insertMap,Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one,Matrix.one_mul,
    ← mulVec_mulVec]
  simp only [rotation,spectralSum,sum_mulVec,smul_mulVec,mulVec_sum,mulVec_smul,smul_sum]
  have lift_map (M : Mat V) (x : V → ℝ) :
      M.map Complex.ofReal *ᵥ Coord.lift x = Coord.lift (M *ᵥ x) := opC_lift M x
  simp only [lift_map]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

lemma component_apply (u : Signal μ I) (m : ℕ) (G : Measurement Bool I)
    (x y : X) (l : Outcome (bandWidth D S)) (b : Bool) :
    component u m l y (G.F b) *ᵥ u.v x =
      exp (score l) •
      (push (pack I (Fin m)) *ᵥ
        ((pin u m D S).F l *ᵥ
          ((extend (Fin m → I) G).F b *ᵥ prodVec (u.v x) ((u.copies m).v y)))) := by
  rw [component,← mulVec_mulVec,response_apply,← mulVec_mulVec,Cut.level,smul_mulVec,
    mulVec_smul]
  change _ = _ • (_ *ᵥ (_ *ᵥ ((G.F b ⊗ₖ (1:Mat (Fin m → I))) *ᵥ _)))
  rw [kron_prodVec,one_mulVec]
  rfl

lemma expansion (u : Signal μ I) (m : ℕ) (D S : ℝ) (p : ℕ)
    (G : Measurement Bool I) (z : ℂ) (x y : X) :
    repack m (inserted u m D S p G z x y) =
      ∑ l : Outcome (bandWidth D S), ∑ b, wave u m S p G z x y l b := by
  rw [inserted,double_rotation]
  funext a
  simp only [repack,Finset.sum_apply,wave,component_apply,split_weight,Pi.smul_apply,
    Coord.lift,push_apply]
end LogRank.TangentArity.Cut
end

-- LogRank.TangentFinish.Weight
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

variable {G : Measurement Bool I} {z : ℂ} {x y : X}

lemma phase_keep (hz : z.re = 1) (c d : ℝ) :
    ‖phaseWeight z c (penalty d false)‖ = 1 := by
  rw [phase_norm hz]; simp [penalty]

lemma phase_drop (hz : z.re = 1) (c : ℝ) (hs : 0 < S) :
    ‖phaseWeight z c (penalty (log (S^p)) true)‖ = (S^p)⁻¹ := by
  rw [phase_norm hz]
  change exp (-log (S^p)) = _
  rw [exp_neg,exp_log (pow_pos hs p)]

lemma wave_size (hx : 0 < μ x) (hy : 0 < μ y) {P U : ℝ}
    (l : Outcome U) (b : Bool) (hg : Op (G.F b) 1) (hl : exp (score l) ≤ P) :
    cnorm (wave u m S p G z x y l b) ≤
      ‖phaseWeight z (score l) (penalty (log (S^p)) b)‖ * P := by
  rw [wave,cnorm_smul,cnorm_lift]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he := (component_op (u:=u) (m:=m) hy hg hl).apply (u.v x)
  rwa [norm_unit u x hx,mul_one] at he

namespace Budget
variable (g : Budget I m n p A m₀ S k q C D Z L Lr)
include g

lemma wave_true (hx : 0 < μ x) (hy : 0 < μ y) (hz : z.re = 1)
    (hg : Op (G.F true) 1) (l : Outcome (bandWidth D S)) :
    cnorm (wave u m S p G z x y l true) ≤ 1 := by
  refine (wave_size hx hy l true hg (g.field l)).trans ?_
  rw [phase_drop hz _ g.pos,inv_mul_cancel₀ (pow_pos g.pos p).ne']

lemma wave_all (hx : 0 < μ x) (hy : 0 < μ y) (hz : z.re = 1)
    (hg : ∀ i, Op (G.F i) 1) (l : Outcome (bandWidth D S)) (b : Bool) :
    cnorm (wave u m S p G z x y l b) ≤ S^p := by
  cases b
  · refine (wave_size hx hy l false (hg _) (g.field l)).trans ?_
    rw [phase_keep hz,one_mul]
  · exact (g.wave_true hx hy hz (hg _) l).trans (one_le_pow₀ g.one)

lemma rough (hx : 0 < μ x) (hy : 0 < μ y) (hz : z.re = 1) (hg : ∀ i, Op (G.F i) 1) :
    cnorm (inserted u m D S p G z x y) ≤ 2*q^2 := by
  rw [← norm_repack,expansion]
  refine (cnorm_sum _ _).trans ?_
  refine (sum_le_sum fun l _ => (cnorm_sum _ _).trans
    (sum_le_sum fun b _ => g.wave_all hx hy hz hg l b)).trans ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_bool,Nat.cast_ofNat]
  apply le_trans (b := q*(2*q))
  · have h := g.pos
    have hq := g.room.pos
    gcongr
    · exact g.levels_le.trans g.size
    · exact g.cap
  exact (by ring_nf; exact le_rfl)

end Budget
end LogRank.TangentArity.Cut
end

-- LogRank.TangentFinish.Channels
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

variable {G : Measurement Bool I} {z : ℂ} {x y : X}

def channelCost (S Z : ℝ) := 10^4*√S*Z^2

variable {l : Outcome (bandWidth D S)}

namespace Budget
variable (g : Budget I m n p A m₀ S k q C D Z L Lr)
include g

omit [DecidableEq I] in
lemma cost_one : 1 ≤ channelCost S Z := by
  apply one_le_mul_of_one_le_of_one_le
  · exact one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_sqrt.mpr g.one)
  exact one_le_pow₀ g.z

lemma channel (hx : 0 < μ x) (hy : 0 < μ y) (hz : z.re = 1)
    (hg : ∀ i, Op (G.F i) 1)
    (hl : l ≠ 0 → Tests (Coord.lift (component u m l y (G.F false) *ᵥ u.v x))
      (channelCost S Z) (S^1000)) (b : Bool) :
    Tests (wave u m S p G z x y l b) (channelCost S Z) (S^1000) := by
  cases b
  · by_cases hn : l = 0
    · refine Tests.unit ?_ g.cost_one (one_le_pow₀ g.one)
      have h₀ : exp (score l) ≤ 1 := by simp [hn,PowersBlocks.score]
      refine (wave_size hx hy l false (hg _) h₀).trans ?_
      rw [phase_keep hz,one_mul]
    · exact (hl hn).scale (phase_keep hz _ _)
  · exact Tests.unit (g.wave_true hx hy hz (hg _) l) g.cost_one (one_le_pow₀ g.one)

lemma combine (hx : 0 < μ x) (hy : 0 < μ y) (hz : z.re = 1)
    (hg : ∀ i, Op (G.F i) 1)
    (hl : ∀ l : Outcome (bandWidth D S), l ≠ 0 →
      Tests (Coord.lift (component u m l y (G.F false) *ᵥ u.v x)) (channelCost S Z) (S^1000)) :
    Tests (repack m (inserted u m D S p G z x y)) (2*Z*channelCost S Z) (S^1000) := by
  rw [expansion]
  have he := Tests.sum (fun l => Tests.sum (g.channel hx hy hz hg (hl l)))
  apply he.mono _ (pow_nonneg g.pos.le _)
  rw [Fintype.card_bool,Nat.cast_ofNat,← mul_assoc,mul_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g.alphabet (by norm_num))
    (zero_le_one.trans g.cost_one)

end Budget
end LogRank.TangentArity.Cut
end

-- LogRank.TangentFinish.Samples
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

variable {s : ℕ} {P : X → Prop} {Q : X → X → Prop}

lemma Usual.expected (h : Usual μ q s P) {f : X → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ x, 0 < μ x → f x ≤ b) (hp : ∀ x, 0 < μ x → P x → f x ≤ a) :
    μ.E f ≤ a + b * exp (-(q^s)) := by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hb))
  rw [Law.prob_E,← Law.E_mul_left,← μ.E_const a,← Law.E_add]
  apply μ.E_mono
  intro x hx
  by_cases h' : P x
  · simp only [h',not_true_eq_false,ite_false,mul_zero,add_zero]
    exact hp x hx h'
  · rw [ite_eq_left h',mul_one]
    exact (hf x hx).trans (le_add_of_nonneg_left ha)

lemma Usual.independent (h : Usual μ q (s+1) P) (r : Room k q)
    (hv : ∀ y, 0 < μ y → P y → Usual μ q (s+1) (fun x => Q x y)) :
    Usual (μ.samples Bool) q s (fun w => Q (w true) (w false)) := by
  rw [Usual,Law.prob_E]
  rw [samples_bool μ (fun x y => @ite ℝ (¬Q x y) (Classical.propDecidable _) 1 0)]
  apply le_trans _ (r.pair s)
  have ht := h.expected (f:=fun y => μ.prob (fun x => ¬Q x y)) (b:=1)
    (exp_pos (-(q^(s+1)))).le zero_le_one (fun _ _ => μ.prob_le_one _) hv
  simp only [one_mul,Law.prob_E] at ht
  exact ht
end LogRank.TangentArity.Cut
end

-- LogRank.TangentFinish.Typical
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

variable {G : Measurement Bool I} {z : ℂ} {x y : X}

def strength (S Z : ℝ) := 2*Z*channelCost S Z

namespace Budget
variable (g : Budget I m n p A m₀ S k q C D Z L Lr)
include g

lemma typical_tests (h : Grouping) (hn : NoProduct u q p (m+1) m₀ A)
    (hi : u.ensemble.Isotropic 2) (hc : Scalar μ k 1 u.v)
    (hg : ∀ i, Op (G.F i) 1) (hz : z.re = 1)
    (hp : Usual μ q 11996 (fun y => ∀ l : Outcome (bandWidth D S), l ≠ 0 →
      Ready (component u m l y (G.F false)) S p)) :
    Usual (μ.samples Bool) q 9998 (fun w =>
      Tests (repack m (inserted u m D S p G z (w true) (w false)))
        (strength S Z) (S^1000)) := by
  apply Usual.independent (Q := fun x y =>
      Tests (repack m (inserted u m D S p G z x y)) (strength S Z) (S^1000))
    (hp.weaken g.room (by decide)) g.room
  intro y hy hr
  let F (l : Outcome (bandWidth D S)) (x : X) := l ≠ 0 →
    Tests (Coord.lift (component u m l y (G.F false) *ᵥ u.v x)) (channelCost S Z) (S^1000)
  have he (l : Outcome (bandWidth D S)) : Usual μ q 10000 (F l) := by
    by_cases hl : l = 0
    · exact Usual.everywhere (fun x _ hn => (hn hl).elim)
    · exact (h g hn hi hc _ (hr l hl)).mono (fun _ _ ht _ => ht)
  have hall := Usual.every g.room (by decide : 100 ≤ 9999)
    ((g.levels_le.trans g.size).trans g.room.short) he
  exact hall.mono (fun x hx hh => g.combine hx hy hz hg hh)

end Budget
end LogRank.TangentArity.Cut
end

-- LogRank.TangentSym.Main
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open ScaleTransfer.Coord Entropy.Law
open scoped Classical Matrix Kronecker ComplexOrder

namespace Total
variable {I A H : Type} [Fintype I] [Fintype A] [DecidableEq A] [Fintype H]

def act (e : (A → I) ≃ H) (σ : Equiv.Perm A) : Equiv.Perm H :=
  (e.symm.trans (Equiv.arrowCongr σ.symm (Equiv.refl I))).trans e

def average (e : (A → I) ≃ H) : Mat H :=
  ∑ σ : Equiv.Perm A, uniform (Equiv.Perm A) σ • push (act e σ).symm

omit [Fintype I] in
lemma op_average (e : (A → I) ≃ H) (f : H → ℂ) (z : A → I) :
    opC (average e) f (e z) = Transport.sym (f ∘ e) z := by
  have he (σ : Equiv.Perm A) : act e σ (e z) = e (z ∘ σ) := by
    simp only [act,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  have hm (σ : Equiv.Perm A) : opC (push (act e σ).symm) f (e z) = f (e (z ∘ σ)) := by
    rw [opC_push,Equiv.symm_symm,he]
  simp only [average,opC,mulVec_apply,dotProduct,Matrix.row_apply,Matrix.map_apply,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul,
    sum_mul,mul_assoc,Transport.sym,meanC,Function.comp_apply]
  rw [sum_comm]
  exact sum_congr rfl fun σ _ => by rw [← Finset.mul_sum]; exact congrArg (_ * ·) (hm σ)

omit [Fintype I] in
lemma fixed (e : (A → I) ≃ H) (v : I → ℝ) (f : H → ℝ)
    (hf : ∀ z, f (e z) = ∏ i, v (z i)) :
    (average e)ᵀ *ᵥ f = f := by
  funext h
  obtain ⟨z,rfl⟩ := e.surjective h
  have ht (σ : Equiv.Perm A) : f ((act e σ).symm (e z)) = f (e z) := by
    have he : (act e σ).symm (e z) = e (z ∘ σ.symm) := by
      simp only [act,Equiv.symm_trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [he,hf,hf]
    exact σ.symm.prod_comp (fun i => v (z i))
  simp only [average,transpose_sum,transpose_smul,sum_mulVec,smul_mulVec,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,push_tr_apply,ht,← Finset.sum_mul,
    Law.total,one_mul]

def curry (I : Type) (m n : ℕ) :
    (Fin n × Option (Fin m) → I) ≃ (Fin n → I × (Fin m → I)) :=
  (Equiv.curry (Fin n) (Option (Fin m)) I).trans
    (Equiv.arrowCongr (Equiv.refl (Fin n)) (pack I (Fin m)).symm)

omit [Fintype I] in
lemma repeated_eq (m n : ℕ) (w : I × (Fin m → I) → ℂ) :
    pw n w ∘ curry I m n =
      Transport.repeated (fun a => w ((pack I (Fin m)).symm a)) n := rfl

end Total

theorem projection {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    {μ : Law X} (u : Signal μ I) (m n : ℕ) :
    ∃ D : Mat (Fin n → I × (Fin m → I)),
      (∀ x, 0 < μ x → Dᵀ *ᵥ ((u.prod (u.copies m)).copies n).v x =
        ((u.prod (u.copies m)).copies n).v x) ∧
      ∀ w : I × (Fin m → I) → ℂ, cnorm (opC D (pw n w)) ≤ cnorm w ^ n ∧
        cnorm (opC D (pw n w)) =
          cnorm (Transport.sym (Transport.repeated (fun a => w ((pack I (Fin m)).symm a)) n)) := by
  let e := Total.curry I m n
  refine ⟨Total.average e,?_,?_⟩
  · intro x _
    refine Total.fixed e (u.v x) _ (fun z => ?_)
    rw [Fintype.prod_prod_type]
    simp_rw [Fintype.prod_option]
    rfl
  intro w
  have ht : cnorm (opC (Total.average e) (pw n w)) =
      cnorm (Transport.sym (pw n w ∘ e)) := by
    rw [cnorm,cnorm]
    exact congrArg sqrt (Fintype.sum_equiv e _ _
      (fun z => by rw [Total.op_average])).symm
  refine ⟨?_,ht.trans (by rw [show e = Total.curry I m n by rfl,Total.repeated_eq])⟩
  rw [ht,← cnorm_pw]
  refine (le_of_sq_le_sq (Transport.cnorm_sym _) (cnorm_nn _)).trans_eq ?_
  rw [cnorm,cnorm]
  exact congrArg sqrt (Fintype.sum_equiv e _ _ (fun _ => rfl))

end LogRank.TangentArity.Cut
end

-- LogRank.TangentFinish.Fine
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

namespace Budget
variable (g : Budget I m n p A m₀ S k q C D Z L Lr)
include g

omit [DecidableEq I] in
lemma strong_one : 1 ≤ strength S Z :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) g.z) g.cost_one

omit [DecidableEq I] in
lemma strong_cost : 2 * (1024 * strength S Z) ≤ exp (toll S Z) := by
  have hs := g.pos
  have hz := zero_lt_one.trans_le g.z
  rw [toll,exp_log (by positivity),strength,channelCost]
  have h : 0 ≤ √S * Z^3 := by positivity
  linarith only [h]

omit [DecidableEq I] in
lemma count_pos : 1 ≤ n := by
  have h : 1 ≤ (5000*S*S^1000)^10 :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) g.one) (one_le_pow₀ g.one))
  exact_mod_cast h.trans g.long

lemma fine {w : I × (Fin m → I) → ℂ}
    (h : Tests (repack m w) (strength S Z) (S^1000)) :
    cnorm (Transport.sym (Transport.repeated (repack m w) n)) ≤
      (1024 * strength S Z)^n := by
  apply Transport.symmetric_bound (by simp) (one_le_pow₀ g.one)
    (zero_lt_one.trans_le g.strong_one) h.2 h.1
  rw [Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  apply le_trans _ g.long
  have hs := g.pos
  gcongr
  exact g.count

end Budget
end LogRank.TangentArity.Cut
end

-- LogRank.TangentFinish.Tail
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
    {u : Signal μ I} {m n p A m₀ L Lr : ℕ} {S k q C D Z : ℝ}

namespace Room
variable (g : Room k q)
include g

lemma moment_error (hn : (n:ℝ) ≤ q) :
    ((2*q^2)^n)^2 * exp (-(q^9998)) ≤ 1 := by
  have hp := g.pos
  have h₁ : 0 < 2 * q^2 := by positivity
  have h₂ := log_le_self h₁.le
  have h₃ : (n:ℝ) * log (2*q^2) ≤ q * (2*q^2) :=
    (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans
      (mul_le_mul_of_nonneg_right hn h₁.le)
  rw [← log_le_log_iff (by positivity) (by norm_num),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_exp,log_one,Nat.cast_ofNat]
  have h₄ : 4*q^3 ≤ q^9998 := by
    apply le_trans _ (g.mono (by decide : 4 ≤ 9998))
    apply le_trans _ (g.next 3)
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith only [h₃,h₄]

end Room

lemma transport_moment (g : Room k q) {a c : ℝ} (ha : 1 ≤ a) (hc : 2*a ≤ exp c)
    (hn : (n:ℝ) ≤ q) (hn' : 1 ≤ n) : (a^n)^2 + ((2*q^2)^n)^2 * exp (-(q^9998)) ≤
      exp (2*(n*c)) := by
  have hp := zero_lt_one.trans_le ha
  have h₁ : 1 ≤ (a^n)^2 := one_le_pow₀ (one_le_pow₀ ha)
  have h₂ : 2 ≤ (2:ℝ)^n := le_self_pow₀ (by norm_num) (by omega)
  calc
    _ ≤ (a^n)^2 + 1 := add_le_add le_rfl (g.moment_error hn)
    _ ≤ (2*a^n)^2 := by nlinarith only [h₁]
    _ ≤ ((2*a)^n)^2 := by rw [mul_pow (2:ℝ) a n]; gcongr
    _ ≤ ((exp c)^n)^2 := by gcongr
    _ = _ := by rw [← exp_nat_mul,← exp_nat_mul,Nat.cast_ofNat]
end LogRank.TangentArity.Cut
end

-- LogRank.TangentFinish.Moment
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker ComplexConjugate
open PowersBlocks PowersBlocks.Second ScaleTransfer.Coord ScaleCuts

set_option maxHeartbeats 800000 in
theorem right_of_grouping (h : Grouping) : RightBound := by
  intro X I _ _ _ μ u m n p A m₀ L Lr S k q C D Z g hn hi hc G hg hp
  obtain ⟨P,hP,hproj⟩ := projection u m n
  refine ⟨P,hP,?_⟩
  intro z hz
  let v (w : Bool → X) := inserted u m D S p G z (w true) (w false)
  change (μ.samples Bool).E (fun w => cnorm (opC P (pw n (v w)))^2) ≤ _
  have he := g.typical_tests h hn hi hc hg hz hp
  have h₁ : 1 ≤ 1024 * strength S Z :=
    one_le_mul_of_one_le_of_one_le (by norm_num) g.strong_one
  refine le_trans ?_ (transport_moment g.room h₁ g.strong_cost g.short g.count_pos)
  apply he.expected (sq_nonneg _) (sq_nonneg _)
  · intro w hw
    have hx := Law.tensor_pos (fun _ => μ) hw true
    have hy := Law.tensor_pos (fun _ => μ) hw false
    exact pow_le_pow_left₀ (cnorm_nn _) ((hproj _).1.trans
      (pow_le_pow_left₀ (cnorm_nn _) (g.rough hx hy hz hg) _)) _
  · intro w _ hw
    rw [(hproj _).2]
    exact pow_le_pow_left₀ (cnorm_nn _) (g.fine (w:=v w) hw) _
end LogRank.TangentArity.Cut
end

-- LogRank.TangentFinish.Main
noncomputable section
namespace LogRank.TangentArity

theorem inverse_of_grouping (h : Cut.Grouping) :
    ∃ B H A : ℕ, 1 ≤ B ∧ 1 ≤ H ∧ 1 ≤ A ∧ Inverse B H A ∧ SmallInverse B H A :=
  Cut.inverse_of_right (Cut.right_of_grouping h)

end LogRank.TangentArity
end

-- LogRank.TangentArity.Main
noncomputable section
namespace LogRank.TangentArity

theorem inverse :
    ∃ B H A : ℕ, 1 ≤ B ∧ 1 ≤ H ∧ 1 ≤ A ∧ Inverse B H A ∧ SmallInverse B H A :=
  inverse_of_grouping Cut.grouping

end LogRank.TangentArity
end

-- LogRank.TangentOptimize.Restrict
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

lemma restrict {P : X → Prop} {T : ℝ} (ht : 0 < T) (hp : T⁻¹ ≤ μ.prob P) :
    ∃ ν : Law X, Change μ ν (log T) ∧ ∀ x, 0 < ν x → P x := by
  have h := (inv_pos.mpr ht).trans_le hp
  refine ⟨μ.condition P,(change_condition P h).mono ?_,
    fun x hx => ((μ.condition_pos_iff P h x).mp hx).2⟩
  have ht' := log_le_log (inv_pos.mpr ht) hp
  rw [log_inv] at ht'
  linarith

lemma choose_cover {T : ℝ} {n : ℕ} (P : ℕ → X → Prop) (ht : 0 < T)
    (hn : (n:ℝ)+1 ≤ T) (hp : ∀ x, 0 < μ x → ∃ i ≤ n, P i x) :
    ∃ (ν : Law X) (i : ℕ), Change μ ν (log T) ∧ ∀ x, 0 < ν x → P i x := by
  have h : (1:ℝ) ≤ ∑ i ∈ range (n+1), μ.prob (P i) := by
    simp only [Law.prob_E,← Law.E_sum_finset]
    refine μ.le_E_of_forall_le fun x hx => ?_
    obtain ⟨i,hi,he⟩ := hp x hx
    refine le_trans ?_ (single_le_sum (f := fun j => if P j x then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) (mem_range.mpr (Nat.lt_succ_of_le hi)))
    exact (ite_eq_left he).symm.le
  have h' : ∃ i, T⁻¹ ≤ μ.prob (P i) := by
    by_contra! ha
    have hh := sum_lt_sum_of_nonempty (show (range (n+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
      (fun j _ => ha j)
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
      ← div_eq_mul_inv] at hh
    have hc := (lt_div_iff₀ ht).mp (h.trans_lt hh)
    linarith
  obtain ⟨i,hi⟩ := h'
  obtain ⟨ν,hν,hp⟩ := restrict ht hi
  exact ⟨ν,i,hν,hp⟩

lemma markov {q : X → ℝ} {ε : ℝ} (he : 0 < ε) (hn : ∀ x, 0 ≤ q x)
    (hq : μ.E q ≤ ε/2) :
    ∃ ν : Law X, Change μ ν (log 2) ∧ ∀ x, 0 < ν x → q x ≤ ε := by
  apply restrict (by norm_num)
  rw [Law.prob_E]
  apply le_of_mul_le_mul_right _ he
  rw [← Law.E_mul_right]
  have h : ε ≤ μ.E (fun x => (if q x ≤ ε then (1:ℝ) else 0)*ε) + μ.E q := by
    rw [← Law.E_add]
    refine μ.le_E_of_forall_le fun x _ => ?_
    split
    · linarith [hn x]
    · linarith
  linarith

lemma simultaneous {I : Type} [Fintype I] (g : I → X → ℝ) {ε δ : ℝ}
    (hε : 0 < ε) (he : ∀ i, μ.E (fun x => g i x ^ 2) ≤ δ^2)
    (hδ : (Fintype.card I : ℝ)*δ^2 ≤ ε^2/2) :
    ∃ ν : Law X, Change μ ν (log 2) ∧ ∀ i x, 0 < ν x → g i x ≤ ε := by
  let q (x : X) := ∑ i, g i x^2
  have h : μ.E q ≤ ε^2/2 := by
    unfold q
    rw [Law.E_sum μ (fun i x => g i x ^ 2)]
    exact ((sum_le_sum fun i (_ : i ∈ univ) => he i).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul])).trans hδ
  obtain ⟨ν,hν,hp⟩ := markov (by positivity : 0 < ε^2)
    (fun x => sum_nonneg fun _ _ => sq_nonneg _) h
  refine ⟨ν,hν,fun i x hx => le_of_sq_le_sq ?_ hε.le⟩
  exact (single_le_sum (f := fun j => g j x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans (hp _ hx)

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Objective
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def radial (ρ : ℝ) (v : Z → ℝ) := ρ^2 + v ⬝ᵥ v

def charge (H ρ : ℝ) (v : Z → ℝ) := (log (radial ρ v) - log (ρ^2))/(2*H^2)

def baseline (u t : Y → ℝ) (x : V → ℝ) (H : ℝ) := score u t - (x ⬝ᵥ x)/(2*H^2)

def objective (u : Y → ℝ) (Q : Matrix Y (V × V) ℝ) (F : Matrix Y V ℝ)
    (P : Matrix Z V ℝ) (c : Z → ℝ) (H ρ : ℝ) (x : V → ℝ) :=
  baseline u (polynomial Q F x) x H - charge H ρ (P *ᵥ x - c)

variable {H ρ : ℝ} {u t : Y → ℝ} {x : V → ℝ} {v : Z → ℝ}
    {Q : Matrix Y (V × V) ℝ} {F : Matrix Y V ℝ} {P : Matrix Z V ℝ} {c : Z → ℝ}

lemma score_eq (u t : Y → ℝ) :
    score u t = (vnorm u^2 - vnorm (u-t)^2)/2 := by
  rw [score,vnorm_sq,vnorm_sq,dot_sub_sq]
  ring

lemma radial_pos (hρ : 0 < ρ) (v : Z → ℝ) : 0 < radial ρ v :=
  (add_pos_of_pos_of_nonneg (by positivity) (dot_nn _))

lemma charge_nn (hρ : 0 < ρ) (v : Z → ℝ) : 0 ≤ charge H ρ v :=
  div_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity)
    (le_add_of_nonneg_right (dot_nn _)))) (by positivity)

lemma baseline_le : baseline u t x H ≤ score u t :=
  sub_le_self _ (div_nonneg (dot_nn _) (by positivity))

lemma score_max (hu : vnorm u ≤ 1) (t : Y → ℝ) : score u t ≤ 1/2 := by
  rw [score_eq]
  nlinarith only [sq_nonneg (vnorm (u-t)),pow_le_pow_left₀ (vnorm_nn _) hu 2]

lemma objective_le (hρ : 0 < ρ) :
    objective u Q F P c H ρ x ≤ baseline u (polynomial Q F x) x H :=
  sub_le_self _ (charge_nn hρ _)

lemma baseline_bounds (hH : 0 < H) (hu : vnorm u ≤ 1)
    (hx : 0 ≤ baseline u t x H) : vnorm x ≤ H ∧ vnorm (u-t) ≤ 1 := by
  have h : x ⬝ᵥ x / (2*H^2) ≤ 1/2 := le_trans (sub_nonneg.mp hx) (score_max hu t)
  rw [div_le_iff₀ (by positivity), ← vnorm_sq] at h
  have hh := hx.trans baseline_le
  rw [score_eq] at hh
  constructor
  · exact le_of_sq_le_sq (by linarith) hH.le
  · exact le_of_sq_le_sq (by linarith only [hh,pow_le_pow_left₀ (vnorm_nn _) hu 2]) zero_le_one

lemma objective_bounds (hH : 0 < H) (hρ : 0 < ρ) (hu : vnorm u ≤ 1)
    (hx : 0 ≤ objective u Q F P c H ρ x) :
    vnorm x ≤ H ∧ vnorm (u-polynomial Q F x) ≤ 1 :=
  baseline_bounds hH hu (hx.trans (objective_le hρ))

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Slope
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def HasSlope (f : ℝ → Y → ℝ) (v : Y → ℝ) :=
  ∀ i, HasDerivAt (fun t => f t i) (v i) 0

namespace HasSlope

variable {f g : ℝ → Y → ℝ} {v w : Y → ℝ}

omit [Fintype Y] in
lemma const (v : Y → ℝ) : HasSlope (fun _ => v) 0 := fun _ => hasDerivAt_const _ _

omit [Fintype Y] in
lemma line (x v : Y → ℝ) : HasSlope (fun t : ℝ => x + t • v) v := by
  intro i
  simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul, id_eq,one_mul,zero_add] using
    (hasDerivAt_const (0:ℝ) (x i)).fun_add ((hasDerivAt_id (0:ℝ)).mul_const (v i))

omit [Fintype Y] in
lemma add (hf : HasSlope f v) (hg : HasSlope g w) : HasSlope (fun t => f t + g t) (v+w) :=
  fun i => (hf i).fun_add (hg i)

omit [Fintype Y] in
lemma sub (hf : HasSlope f v) (hg : HasSlope g w) : HasSlope (fun t => f t - g t) (v-w) :=
  fun i => (hf i).fun_sub (hg i)

lemma dot (hf : HasSlope f v) (hg : HasSlope g w) :
    HasDerivAt (fun t => f t ⬝ᵥ g t) (v ⬝ᵥ g 0 + f 0 ⬝ᵥ w) 0 := by
  simp only [dotProduct,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (A := fun i t => f t i * g t i) fun i _ => (hf i).fun_mul (hg i)

omit [Fintype Z] in
lemma map (hf : HasSlope f v) (A : Matrix Z Y ℝ) :
    HasSlope (fun t => A *ᵥ f t) (A *ᵥ v) := by
  intro i
  simpa only [zero_dotProduct,zero_add,mulVec] using (const (A i)).dot hf

omit [Fintype Y] in
lemma square (hf : HasSlope f v) :
    HasSlope (fun t => prodVec (f t) (f t)) (prodVec v (f 0) + prodVec (f 0) v) :=
  fun i => (hf i.1).fun_mul (hf i.2)

omit [Fintype Z] in
lemma poly (hf : HasSlope f v) (Q : Matrix Z (Y × Y) ℝ) (F : Matrix Z Y ℝ) :
    HasSlope (fun t => polynomial Q F (f t)) (jac Q F (f 0) *ᵥ v) := by
  rw [jac_apply,show F *ᵥ v + Q *ᵥ prodVec (f 0) v + Q *ᵥ prodVec v (f 0) =
      Q *ᵥ (prodVec v (f 0)+prodVec (f 0) v) + F *ᵥ v by rw [mulVec_add]; abel]
  exact (hf.square.map Q).add (hf.map F)

lemma normSq (hf : HasSlope f v) :
    HasDerivAt (fun t => f t ⬝ᵥ f t) (2*(f 0 ⬝ᵥ v)) 0 := by
  simpa only [dotProduct_comm v (f 0),two_mul] using hf.dot hf

lemma score_deriv (hf : HasSlope f v) (u : Y → ℝ) :
    HasDerivAt (fun t => score u (f t)) ((u-f 0) ⬝ᵥ v) 0 := by
  have h := ((const u).dot hf).fun_sub (hf.normSq.div_const 2)
  rw [zero_dotProduct,zero_add,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  rw [sub_dotProduct]
  exact h

end HasSlope

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Maximum
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {H ρ : ℝ} {u t : Y → ℝ} {x : V → ℝ} {v : Z → ℝ}
    {Q : Matrix Y (V × V) ℝ} {F : Matrix Y V ℝ} {P : Matrix Z V ℝ} {c : Z → ℝ}

lemma objective_continuous (u : Y → ℝ) (Q : Matrix Y (V × V) ℝ) (F : Matrix Y V ℝ)
    (P : Matrix Z V ℝ) (c : Z → ℝ) (H : ℝ) (hρ : 0 < ρ) :
    Continuous (objective u Q F P c H ρ) := by
  have h : Continuous (fun x => log (radial ρ (P *ᵥ x - c))) := by
    refine Continuous.log ?_ (fun x => (radial_pos hρ _).ne')
    simp only [radial,dotProduct,Pi.sub_apply,mulVec]
    fun_prop
  unfold objective charge
  have hbase : Continuous (fun x => baseline u (polynomial Q F x) x H) := by
    simp only [baseline,score,polynomial,Pi.add_apply,prodVec,mulVec,dotProduct]
    fun_prop
  exact hbase.sub ((h.sub continuous_const).div_const _)

lemma in_box (hx : vnorm x ≤ H) :
    x ∈ Set.Icc (fun _ => -H) (fun _ => H) := by
  have hh (i : V) : |x i| ≤ H := by
    apply le_trans _ hx
    apply le_of_sq_le_sq _ (vnorm_nn _)
    rw [sq_abs,vnorm_sq,dot_sq]
    exact single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)
  exact ⟨fun i => (abs_le.mp (hh i)).1,fun i => (abs_le.mp (hh i)).2⟩

lemma max_exists (hH : 0 < H) (hρ : 0 < ρ) (hu : vnorm u ≤ 1)
    (hx : 0 ≤ objective u Q F P c H ρ x) :
    ∃ y, ∀ z, objective u Q F P c H ρ z ≤ objective u Q F P c H ρ y := by
  have hc := in_box (objective_bounds hH hρ hu hx).1
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hc⟩
    (objective_continuous u Q F P c H hρ).continuousOn
  refine ⟨y,fun z => ?_⟩
  rcases le_total (objective u Q F P c H ρ z) 0 with hn|hp
  · exact hn.trans (hx.trans (hy hc))
  · exact hy (in_box (objective_bounds hH hρ hu hp).1)

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.FirstVariation
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {H ρ : ℝ} {u t : Y → ℝ} {x : V → ℝ} {v : Z → ℝ}
    {Q : Matrix Y (V × V) ℝ} {F : Matrix Y V ℝ} {P : Matrix Z V ℝ} {c : Z → ℝ}

lemma charge_deriv {f : ℝ → Z → ℝ} {w : Z → ℝ} (hf : HasSlope f w) (H : ℝ) (hρ : 0 < ρ) :
    HasDerivAt (fun t => charge H ρ (f t))
      ((2*(f 0 ⬝ᵥ w) / radial ρ (f 0))/(2*H^2)) 0 := by
  have h := (hasDerivAt_const (0:ℝ) (ρ^2)).fun_add hf.normSq
  rw [zero_add] at h
  have hh := ((h.log (radial_pos hρ _).ne').fun_sub (hasDerivAt_const (0:ℝ)
    (log (ρ^2)))).div_const (2*H^2)
  rw [sub_zero] at hh
  exact hh

lemma objective_deriv (u : Y → ℝ) (Q : Matrix Y (V × V) ℝ)
    (F : Matrix Y V ℝ) (P : Matrix Z V ℝ) (c : Z → ℝ) (H : ℝ) (hρ : 0 < ρ)
    (x w : V → ℝ) :
    HasDerivAt (fun t : ℝ => objective u Q F P c H ρ (x+t • w))
      ((u-polynomial Q F x) ⬝ᵥ (jac Q F x *ᵥ w) - 2*(x ⬝ᵥ w)/(2*H^2) -
        (2*((P *ᵥ x-c) ⬝ᵥ (P *ᵥ w))/radial ρ (P *ᵥ x-c))/(2*H^2)) 0 := by
  have h := HasSlope.line x w
  have ha := (h.map P).sub (HasSlope.const c)
  rw [sub_zero] at ha
  have ht := (((h.poly Q F).score_deriv u).fun_sub (h.normSq.div_const (2*H^2))).fun_sub
    (charge_deriv ha H hρ)
  simp only [zero_smul,add_zero] at ht
  exact ht

lemma stationary (hH : 0 < H) (hρ : 0 < ρ)
    (hm : ∀ y, objective u Q F P c H ρ y ≤ objective u Q F P c H ρ x) :
    H^2 • ((jac Q F x)ᵀ *ᵥ (u - polynomial Q F x)) =
      x + (radial ρ (P *ᵥ x-c))⁻¹ • (Pᵀ *ᵥ (P *ᵥ x-c)) := by
  ext i
  let w : V → ℝ := Pi.single i (1:ℝ)
  have h : IsLocalMax (fun t : ℝ => objective u Q F P c H ρ (x+t • w)) 0 :=
    Filter.Eventually.of_forall fun t => by simpa using hm (x+t • w)
  have hh := h.hasDerivAt_eq_zero (objective_deriv u Q F P c H hρ x w)
  rw [mv_dot,mv_dot] at hh
  simp only [w,dotProduct_single,mul_one] at hh
  have hp := radial_pos hρ (P *ᵥ x-c)
  rw [Pi.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  field_simp at hh ⊢
  linarith

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Denominator
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def scaledMap (P : Matrix Z V ℝ) (w : ℝ) := (2*w)⁻¹ • P

def offset (c : Z → ℝ) (w : ℝ) := (2*w)⁻¹ • c

def shift (P : Matrix Z V ℝ) (c : Z → ℝ) (w : ℝ) :=
  -((w^2)⁻¹ • (Pᵀ *ᵥ c))

def nextField (P : Matrix Z V ℝ) (c : Z → ℝ) (w : ℝ) (f : X → V → ℝ) (x : X) :=
  (2*w)⁻¹ • (P *ᵥ f x - c)

def bin (ρ β w : ℝ) (v : Z → ℝ) : Prop :=
  w^2 ≤ radial ρ v ∧ radial ρ v ≤ (1+β)*w^2

variable {P : Matrix Z V ℝ} {c : Z → ℝ} {v : Z → ℝ} {H R β ρ w : ℝ}

omit [Fintype X] [Fintype Z] in
lemma next_eq (P : Matrix Z V ℝ) (c : Z → ℝ) (w : ℝ) (f : X → V → ℝ) (x : X) :
    nextField P c w f x = scaledMap P w *ᵥ f x - offset c w := by
  rw [nextField,scaledMap,smul_mulVec,offset,smul_sub]

lemma bin.norm (hv : bin ρ β w v) (hw : 0 < w) (hb : β ≤ 1/100) :
    vnorm ((2*w)⁻¹ • v) ≤ 1 := by
  rw [vnorm_scale,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity),mul_one]
  apply le_of_sq_le_sq _ (by positivity)
  rw [vnorm_sq]
  have h := hv.2
  unfold radial at h
  nlinarith only [h,sq_nonneg ρ,mul_le_mul_of_nonneg_right hb (sq_nonneg w),sq_nonneg w]

lemma bin.reciprocal (hv : bin ρ β w v) (hw : 0 < w) :
    |(radial ρ v)⁻¹ - (w^2)⁻¹| ≤ β*(w^2)⁻¹ := by
  have h₁ := hv.1
  have h₂ := hv.2
  have h₃ := lt_of_lt_of_le (by positivity) h₁
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ (by positivity) h₁))]
  field_simp
  nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ β from nonneg_of_mul_nonneg_left
      (by linarith only [h₁,h₂] : 0 ≤ β*w^2) (by positivity))]

lemma penalty_eq (P : Matrix Z V ℝ) (c : Z → ℝ) (hw : 0 < w) (x : V → ℝ) :
    penaltyMap (scaledMap P w) *ᵥ x + shift P c w =
      x + (w^2)⁻¹ • (Pᵀ *ᵥ (P *ᵥ x - c)) := by
  rw [penaltyMap,add_mulVec,one_mulVec,smul_mulVec,← mulVec_mulVec,scaledMap,
    transpose_smul,smul_mulVec,smul_mulVec,Matrix.mulVec_smul,smul_smul,smul_smul,
    shift,mulVec_sub,smul_sub]
  rw [show (4:ℝ)*(2*w)⁻¹*(2*w)⁻¹ = (w^2)⁻¹ by field_simp; ring]
  abel

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Bins
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def binCost (H R β : ℝ) := (2*H*R)^2/β+1

def lowerEdge (ρ β : ℝ) (i : ℕ) := √(ρ^2 + (i:ℝ)*(β*ρ^2))

variable {H R β ρ : ℝ} {v : Z → ℝ}

lemma lowerEdge_ge (hρ : 0 < ρ) (hb : 0 < β) (i : ℕ) :
    ρ ≤ lowerEdge ρ β i := by
  rw [lowerEdge,le_sqrt hρ.le (by positivity)]
  exact le_add_of_nonneg_right (by positivity)

lemma in_bin (hρ : 0 < ρ) (hb : 0 < β) (v : Z → ℝ) :
    bin ρ β (lowerEdge ρ β ⌊vnorm v^2/(β*ρ^2)⌋₊) v := by
  have hd : 0 < β*ρ^2 := by positivity
  have h₁ := (le_div_iff₀ hd).mp
    (Nat.floor_le (by positivity : 0 ≤ vnorm v^2/(β*ρ^2)))
  have h₂ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (vnorm v^2/(β*ρ^2)))
  unfold bin radial lowerEdge
  rw [sq_sqrt (by positivity), ← vnorm_sq]
  exact ⟨add_le_add le_rfl h₁, by nlinarith only [h₂,
    show 0 ≤ β*(⌊vnorm v^2/(β*ρ^2)⌋₊:ℝ)*(β*ρ^2) by positivity]⟩

lemma choose_bin {f : X → Z → ℝ} (hρ : 0 < ρ) (hr : ρ⁻¹ ≤ R) (hb : 0 < β)
    (hf : Bdd μ f (2*H)) :
    ∃ (ν : Law X) (w : ℝ), Change μ ν (log (binCost H R β)) ∧ ρ ≤ w ∧
      ∀ x, 0 < ν x → bin ρ β w (f x) := by
  let N := (2*H*R)^2/β
  let P (i : ℕ) (x : X) := bin ρ β (lowerEdge ρ β i) (f x)
  have h : ∀ x, 0 < μ x → ∃ i ≤ ⌊N⌋₊, P i x := by
    intro x hx
    refine ⟨_,?_,in_bin hρ hb _⟩
    apply Nat.floor_mono
    rw [show vnorm (f x)^2/(β*ρ^2) = (vnorm (f x)*ρ⁻¹)^2/β by field_simp]
    have hh := hf x hx
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (vnorm_nn _) (by positivity))
        (mul_le_mul hh hr (by positivity) ((vnorm_nn _).trans hh)) 2) hb.le
  have hn : 0 ≤ N := by unfold N; positivity
  obtain ⟨ν,i,hν,hi⟩ := choose_cover P (by unfold binCost; positivity : 0 < binCost H R β)
    (add_le_add (Nat.floor_le hn) le_rfl) h
  exact ⟨ν,_,hν,lowerEdge_ge hρ hb i,hi⟩

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Tariff
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def magnitude (J : ℕ) (L s : ℝ) := 10^6*((J:ℝ)+1)*L/s

def radius (J : ℕ) (L H s : ℝ) := s/(1000*((J:ℝ)+1)*L*H)

def debit (J : ℕ) (s : ℝ) := s/(20*((J:ℝ)+1))

structure Tariff (J : ℕ) (L s H R : ℝ) : Prop where
  count : 2 ≤ J
  norm : 1 ≤ L
  pos : 0 < s
  score : s ≤ 1/4
  weight : H*s = 10^6*((J:ℝ)+1)*log (magnitude J L s)
  scope : R = magnitude J L s * H

lemma tariff {J : ℕ} {L s : ℝ} (hj : 2 ≤ J) (hl : 1 ≤ L) (hs : 0 < s) (hs' : s ≤ 1/4) :
    Tariff J L s (penalty J L s) (rangeCost J L s) := by
  refine ⟨hj,hl,hs,hs',?_,?_⟩
  · rw [penalty,div_mul_cancel₀ _ hs.ne']
    rfl
  · rw [rangeCost,magnitude]
    ring

namespace Tariff
variable {J : ℕ} {L s H R : ℝ} (p : Tariff J L s H R)
include p

lemma jp : (2:ℝ) ≤ J := by exact_mod_cast p.count

lemma lp : 0 < L := zero_lt_one.trans_le p.norm

lemma mag_large : 10^6*((J:ℝ)+1)*L ≤ (magnitude J L s) := by
  have hl := p.lp
  exact le_div_self (by positivity) p.pos (by linarith only [p.score])

lemma mag : 10^6*((J:ℝ)+1) ≤ (magnitude J L s) :=
  (le_mul_of_one_le_right (by positivity) p.norm).trans p.mag_large

lemma mag2 : 4 ≤ (magnitude J L s) := by linarith only [p.jp,p.mag]

lemma mag1 : 1 ≤ (magnitude J L s) := by linarith only [p.mag2]

lemma magp : 0 < (magnitude J L s) := zero_lt_one.trans_le p.mag1

lemma log1 : 1 ≤ log (magnitude J L s) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  refine le_trans ?_ (log_le_log (by norm_num) p.mag2)
  rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
  linarith

lemma weight_low : 10^6*((J:ℝ)+1) ≤ H*s := by
  rw [p.weight]
  exact le_mul_of_one_le_right (by positivity) p.log1

lemma h_low : 10^6*((J:ℝ)+1) ≤ H :=
  (le_div_self (by positivity) p.pos (by linarith only [p.score])).trans
    ((div_le_iff₀ p.pos).mpr p.weight_low)

lemma h_large : 100 ≤ H := by linarith only [p.h_low,p.jp]

lemma h_one : 1 ≤ H := by linarith only [p.h_large]

lemma hp : 0 < H := zero_lt_one.trans_le p.h_one

lemma hj : (2:ℝ)*J ≤ H := by linarith only [p.h_low,p.jp]

lemma hr : H ≤ R := by
  rw [p.scope]
  exact le_mul_of_one_le_left p.hp.le p.mag1

lemma r_large : 100 ≤ R := p.h_large.trans p.hr

lemma rp : 0 < R := p.hp.trans_le p.hr

lemma jr : J*(L*H) ≤ R := by
  rw [p.scope,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (by linarith only [p.jp]) p.lp.le).trans p.mag_large) p.hp.le

lemma ar {l : ℝ} (h : l ≤ L) : J*l ≤ R :=
  (mul_le_mul_of_nonneg_left (h.trans (le_mul_of_one_le_right p.lp.le p.h_one))
    (Nat.cast_nonneg _)).trans p.jr

lemma logh : log (magnitude J L s) ≤ H := by
  apply le_of_mul_le_mul_right _ p.pos
  rw [p.weight,mul_comm (log _)]
  exact mul_le_mul_of_nonneg_right (by linarith only [p.jp,p.score]) (by linarith only [p.log1])

lemma hlim : PowerLimit (magnitude J L s) 2 H := by
  refine ⟨by linarith only [p.mag2],p.hp.le,?_⟩
  rw [sq]
  have hh : H ≤ (magnitude J L s) * log (magnitude J L s) := by
    unfold magnitude
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ p.pos).mpr
    rw [p.weight]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) p.norm)
      (by linarith only [p.log1])
  exact hh.trans (mul_le_mul_of_nonneg_left
    (by linarith only [log_le_sub_one_of_pos p.magp]) p.magp.le)

lemma rlim : PowerLimit (magnitude J L s) 3 R := by
  rw [p.scope]
  exact (PowerLimit.self p.hlim.base).mul p.hlim

lemma rad_pos {l : ℝ} (hl : 1 ≤ l) : 0 < radius J l H s := by
  have := p.hp
  have := p.pos
  unfold radius
  positivity

lemma rad_low {l : ℝ} (hl : 1 ≤ l) (hl' : l ≤ L) : (radius J l H s)⁻¹ ≤ R := by
  have hs := p.pos
  have hh := p.hp
  rw [radius,inv_div,p.scope,magnitude,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hs.le
  gcongr
  norm_num

lemma debit_pos : 0 < debit J s := div_pos p.pos (by positivity)

lemma debit_small : debit J s ≤ s := div_le_self p.pos.le (by linarith only [p.jp])

end Tariff

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Defect
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable (W : Matrix (X × U) X ℝ)

def defect (J : X → Matrix Y V ℝ) (h : X → Y → ℝ) :=
  action W (fun x => (J x)ᵀ *ᵥ h x) - move (fun x => (J x)ᵀ) (action W h)

omit [Fintype U] [Fintype V] in
lemma defect_fixed (F : Matrix Y V ℝ) (h : X → Y → ℝ) :
    defect W (fun _ => F) h = 0 := by rw [defect,action_linear,sub_self]

omit [Fintype U] [Fintype V] in
lemma defect_add (A B : X → Matrix Y V ℝ) (h : X → Y → ℝ) :
    defect W (A+B) h = defect W A h + defect W B h := by
  have he : (fun x => ((A+B) x)ᵀ *ᵥ h x) =
      (fun x => (A x)ᵀ *ᵥ h x) + fun x => (B x)ᵀ *ᵥ h x := by
    ext x
    simp only [Pi.add_apply,transpose_add,add_mulVec]
  have hf : (fun x => ((A+B) x)ᵀ) = (fun x => (A x)ᵀ) + fun x => (B x)ᵀ := by
    ext
    rfl
  rw [defect,he,hf,action_add,move_plus,defect,defect]
  abel

omit [Fintype U] [Fintype V] in
lemma defect_smul (A : X → Matrix Y V ℝ) (h : X → Y → ℝ) (c : ℝ) :
    defect W (c • A) h = c • defect W A h := by
  have he : (fun x => ((c • A) x)ᵀ *ᵥ h x) = c • fun x => (A x)ᵀ *ᵥ h x := by
    ext x
    simp only [Pi.smul_apply,transpose_smul,smul_mulVec]
  have hf : (fun x => ((c • A) x)ᵀ) = c • fun x => (A x)ᵀ := by
    ext
    rfl
  rw [defect,he,hf,action_smul,move_smul,defect,smul_sub]

def frozen (D : Matrix Y (Z × V) ℝ) (a : X → Z → ℝ) (x : X) :=
  ScaleModel.slice D (a x)

omit [Fintype U] [Fintype X] [Fintype Y] in
lemma frozen_apply (D : Matrix Y (Z × V) ℝ) (a : X → Z → ℝ) (z : X → U × V → ℝ) :
    move (frozen D a) z = liftField D (fun t i => a t i.2.1 * z t (i.1,i.2.2)) := by
  ext x i
  change (ScaleModel.slice D (a x) *ᵥ (fun j => z x (i.1,j))) i.2 = _
  rw [slice_apply]
  rfl

lemma defect_frozen (D : Matrix Y (Z × V) ℝ) (a : X → Z → ℝ) (h : X → Y → ℝ)
    (z : X → U × V → ℝ) :
    pair μ z (defect W (frozen D a) h) = dualGap μ W D a h z := by
  rw [defect,pair_sub,pair_adjoint,frozen_apply]
  simp only [pair,dualGap,funext (adjoint_formula D a h),frozen]

omit [Fintype X] [Fintype Y] in
lemma jac_decompose (F : Matrix Y V ℝ) (Q : Matrix Y (V × V) ℝ)
    (x : X → V → ℝ) {H : ℝ} (hh : 0 < H) :
    (fun t => jac Q F (x t)) = (fun _ => F) +
      H • frozen Q (normalized H x) + H • frozen (reverseInputs Q) (normalized H x) := by
  have he (A : Matrix Y (V × V) ℝ) (t : X) :
      H • frozen A (normalized H x) t = ScaleModel.slice A (x t) := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [smul_mulVec,frozen,slice_apply,slice_apply,← Matrix.mulVec_smul]
    congr 1
    ext i
    change H * (normalized H x t i.1 * _) = x t i.1 * _
    rw [← mul_assoc]
    exact congrArg (fun v => v i.1 * _) (normalized_apply hh x t)
  funext t
  simp only [Pi.add_apply,Pi.smul_apply,he,jac]

omit [Fintype U] in
lemma defect_jac (F : Matrix Y V ℝ) (Q : Matrix Y (V × V) ℝ)
    (x : X → V → ℝ) {H : ℝ} (hh : 0 < H) (h : X → Y → ℝ) :
    defect W (fun t => jac Q F (x t)) h =
      H • defect W (frozen Q (normalized H x)) h +
      H • defect W (frozen (reverseInputs Q) (normalized H x)) h := by
  rw [jac_decompose F Q x hh,defect_add,defect_add,defect_fixed,
    zero_add,defect_smul,defect_smul]

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Weak
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {W : Matrix (X × U) X ℝ} {p : Signal μ S} {v : Signal μ U}
  {K D e b m T ε C : ℝ} {L : ℕ}
  (t : Estimates v p W K D e b m T ε C L)
include t

lemma raw_nn : 0 ≤ raw b m := by
  have hh := t.bound (fun _ (_ : Unit) => 1)
  have he := signal_rms (unitSignal μ)
  change rms μ (fun _ (_ : Unit) => 1) = 1 at he
  rw [he,mul_one] at hh
  exact (rms_nn _ _).trans hh

lemma defect_bound {J : X → Matrix Y V ℝ} {A : ℝ}
    (ha : 0 ≤ A) (hj : ∀ x, 0 < μ x → Op (J x) A)
    {h : X → Y → ℝ} (hh : Bdd μ h 1) :
    rms μ (defect W J h) ≤ 2 * raw b m * A := by
  have he : Bdd μ (fun x => (J x)ᵀ *ᵥ h x) A := by
    intro x hx
    simpa only [mul_one] using (hj x hx).transpose.eval (hh x hx)
  have hx := t.bound h
  have ht : rms μ (action W h) ≤ raw b m :=
    hx.trans (mul_le_of_le_one_right (raw_nn t) (rms_le zero_le_one hh))
  have h₁ := (t.bound _).trans (mul_le_mul_of_nonneg_left (rms_le ha he) (raw_nn t))
  have h₂ := (rms_move ha (fun x hx => (hj x hx).transpose) (action W h)).trans
    (mul_le_mul_of_nonneg_left ht ha)
  exact (rms_sub μ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

variable {Q : Matrix Y (Z × V) ℝ} {A : ℝ} {h : X → Y → ℝ} {a : X → Z → ℝ}

lemma frozen_bound (hq : Op Q A) (ha : Bdd μ a 1) (hh : Bdd μ h 1) :
    rms μ (defect W (frozen Q a) h) ≤ 2 * raw b m * A :=
  defect_bound t hq.nn (fun i hi => (hq.slice _).mono
    (mul_le_of_le_one_right hq.nn (ha i hi))) hh

lemma weak_frozen (hZ : (Fintype.card Z : ℝ) ≤ K^D)
    (hY : (Fintype.card Y : ℝ) ≤ K^D) (hV : (Fintype.card V : ℝ) ≤ K^D)
    (hUV : (Fintype.card (U × V) : ℝ) ≤ K^(2*D))
    (hQ : Op Q A) (ha : Bdd μ a 1) (hna : Named μ p.v a b)
    (hh : Bdd μ h 1) (hnh : Named μ p.v h b)
    {z : X → U × V → ℝ} {ζ : ℝ} (hζ : 0 ≤ ζ) (hz : Almost μ z T ζ) :
    |pair μ z (defect W (frozen Q a) h)| ≤
      error C D e b m ε * A * rms μ z + ζ * (2*raw b m*A) := by
  obtain ⟨B,hb,he⟩ := hz
  let z' x := B *ᵥ z x
  let f := defect W (frozen Q a) h
  have hc : |pair μ z' f| ≤ error C D e b m ε * A * rms μ z := by
    rw [show f = defect W (frozen Q a) h from rfl,defect_frozen]
    exact t.commute a h B z Q A hZ hY hV hUV ha hna hh hnh hb hQ
  have hd : |pair μ (z-z') f| ≤ ζ*(2*raw b m*A) :=
    pair_bound (rms_le hζ he) (frozen_bound t hQ ha hh)
  rw [pair_sub_left] at hd
  have hu := (abs_add_le _ _).trans (add_le_add hc hd)
  rwa [add_sub_cancel] at hu

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Product
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def productGap (W : Matrix (X × U) X ℝ) (Q : Matrix Y (V × V) ℝ)
    (F : Matrix Y V ℝ) (f : X → V → ℝ) :=
  action W (fun x => polynomial Q F (f x)) -
    move (fun x => jac Q F (f x)) (action W f)

omit [Fintype Y] [Fintype U] in
lemma gap_product (W : Matrix (X × U) X ℝ) (Q : Matrix Y (V × V) ℝ)
    (F : Matrix Y V ℝ) (f : X → V → ℝ) :
    productGap W Q F f = liftField Q (leibniz W f f) := by
  have he : (fun x => polynomial Q F (f x)) =
      (fun x => Q *ᵥ prodVec (f x) (f x)) + (fun x => F *ᵥ f x) := rfl
  rw [productGap,he,action_add,action_linear,action_linear]
  ext x i
  let v y := action W f x (i.1,y)
  let t y := action W (fun x => prodVec (f x) (f x)) x (i.1,y)
  change (Q *ᵥ t) i.2 + (F *ᵥ v) i.2 -
      (jac Q F (f x) *ᵥ v) i.2 =
      (Q *ᵥ (t - prodVec v (f x) - prodVec (f x) v)) i.2
  rw [jac_apply,mulVec_sub,mulVec_sub]
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

omit [Fintype U] [Fintype V] in
lemma leibniz_scale (W : Matrix (X × U) X ℝ) (f : X → V → ℝ) (H : ℝ) :
    leibniz W (H • f) (H • f) = H^2 • leibniz W f f := by
  have he : (fun x => prodVec ((H • f) x) ((H • f) x)) =
      H^2 • (fun x => prodVec (f x) (f x)) := by
    ext x i
    simp only [prodVec,Pi.smul_apply,smul_eq_mul]
    ring
  ext x i
  simp only [leibniz,he,action_smul]
  simp only [Pi.smul_apply,smul_eq_mul,leibniz]
  ring

lemma product_bound {W : Matrix (X × U) X ℝ} {p : Signal μ S} {v : Signal μ U}
    {K D e b m T ε C : ℝ} {L : ℕ} (t : Estimates v p W K D e b m T ε C L)
    {Q : Matrix Y (V × V) ℝ} {A : ℝ} (hq : Op Q A) (F : Matrix Y V ℝ)
    {f : X → V → ℝ} {H : ℝ} (hH : 0 < H)
    (hf : Bdd μ f H) (hn : Named μ p.v (normalized H f) b) :
    rms μ (productGap W Q F f) ≤ A * (H^2 * error C D e b m ε) := by
  rw [gap_product]
  have hh := rms_move (μ := μ) hq.nn (A := fun _ => Q) (fun _ _ => hq) (leibniz W f f)
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ hq.nn)
  have he : f = H • normalized H f := funext fun x => (normalized_apply hH f x).symm
  rw [he,leibniz_scale]
  have he' (g : X → U × V × V → ℝ) :
      rms μ (H^2 • g) = H^2 * rms μ g := by
    exact (rms_smul μ g (H^2)).trans (by rw [abs_of_nonneg (sq_nonneg H)])
  rw [he']
  have hu := normalize_bdd hH hf
  exact mul_le_mul_of_nonneg_left (t.product _ _ hu hn hu hn) (sq_nonneg _)

end LogRank.TangentOptimize
end
