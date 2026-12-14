import Conjectures.Goldbach.TgfqtLong.Exterior

/-!
# Monomial homotopy and retraction

Construct the contraction on each monomial component, control its denominators
and assemble the component maps into a deformation retraction.
-/

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {N M L i j : ℕ}

def grad (a : ℂ_[p]) : Op p ℕ :=
  build fun i => (i:ℂ_[p]) • ket p (i-1) + (dworkGamma p * a) • ket p i

def jet (a : ℂ_[p]) : Op p ℕ :=
  build fun i => (i+1:ℂ_[p]) • ket p (i+1) + (dworkGamma p * a) • ket p i

theorem grad_ket (a : ℂ_[p]) (i : ℕ) :
    grad a (ket p i) = (i:ℂ_[p]) • ket p (i-1) + (dworkGamma p * a) • ket p i :=
  build_ket _ _

theorem jet_ket (a : ℂ_[p]) (i : ℕ) :
    jet a (ket p i) = (i+1:ℂ_[p]) • ket p (i+1) + (dworkGamma p * a) • ket p i :=
  build_ket _ _

theorem grad_eval (a : ℂ_[p]) (x : Vec p ℕ) (j : ℕ) :
    grad a x j = (j+1:ℂ_[p])*x (j+1) + dworkGamma p * a * x j := by
  suffices (Finsupp.lapply j).comp (grad a) =
      (j+1:ℂ_[p]) • Finsupp.lapply (j+1) +
        (dworkGamma p * a) • Finsupp.lapply j from DFunLike.congr_fun this x
  apply test
  intro i
  change grad a (ket p i) j = (j+1:ℂ_[p]) * ket p i (j+1) + (dworkGamma p * a) * ket p i j
  rw [grad_ket,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul]
  congr 1
  by_cases h : i = j+1
  · subst i; simp [ket]
  cases i with
  | zero => simp [ket]
  | succ i => simp [ket_at,show i ≠ j by omega]

theorem dual_jet (a : ℂ_[p]) : dual (grad a) (jet a) := by
  intro i j
  rw [grad_eval,jet_ket,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul]
  simp only [ket_at,eq_comm]

def clamp (m n : ℕ) (D : Op p ℕ) := trim p n * D * trim p m

theorem clamp_between (m n : ℕ) (D : Op p ℕ) : Between m n (clamp m n D) := by
  constructor
  · rw [clamp,← mul_assoc,← mul_assoc,trim_sq]
  · rw [clamp,mul_assoc,trim_sq]

theorem dual_clamp (m n : ℕ) {D E : Op p ℕ} (h : dual D E) :
    dual (clamp m n D) (clamp n m E) := by
  rw [clamp,clamp,mul_assoc (trim p m)]
  exact ((trim_dual p n).mul h).mul (trim_dual p m)

theorem Between.add {A B : Op p ℕ} (ha : Between M N A) (hb : Between M N B) :
    Between M N (A+B) := ⟨by rw [mul_add,ha.1,hb.1],by rw [add_mul,ha.2,hb.2]⟩

theorem between_trim (p : ℕ) [Fact p.Prime] (m : ℕ) : Between m m (trim p m) :=
  ⟨trim_sq ..,trim_sq ..⟩

theorem after_grad (a : ℂ_[p]) {H : Op p ℕ} (h : Between N M H)
    (hi : i < M) (j : ℕ) :
    (H * clamp M N (grad a)) (ket p i) j =
      (i:ℂ_[p]) * H (ket p (i-1)) j + (dworkGamma p*a) * H (ket p i) j := by
  rw [clamp,← mul_assoc,← mul_assoc,h.2,mul_apply_eq_comp,trim_ket,ite_eq_left hi,
    mul_apply_eq_comp,grad_ket,map_add,map_smul,map_smul,Finsupp.add_apply,
    Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul]

theorem grad_after (a : ℂ_[p]) {H : Op p ℕ} (h : Between N M H)
    (i : ℕ) (hj : j < N) :
    (clamp M N (grad a) * H) (ket p i) j =
      (j+1:ℂ_[p]) * H (ket p i) (j+1) + (dworkGamma p*a) * H (ket p i) j := by
  rw [clamp,mul_assoc,h.1,mul_apply_eq_comp,mul_apply_eq_comp,trim_eval,ite_eq_left hj,grad_eval]

def scaled (A : ℕ → ℕ → ℂ_[p]) (i j : ℕ) :=
  (ladder p j / (ladder p i * dworkGamma p)) * A i j

def ratio (p : ℕ) [Fact p.Prime] (i j : ℕ) := ladder p j / ladder p i

theorem ratio_eq (p : ℕ) [Fact p.Prime] (i j : ℕ) :
    ratio p i j * ket p i j = ket p i j := by
  by_cases h : i = j
  · subst j; rw [ratio,div_self (ladder_ne _ _),one_mul]
  · rw [ket_ne h,mul_zero]

variable (a : ℂ_[p]) (A : ℕ → ℕ → ℂ_[p])

theorem same_idx (i j : ℕ) :
    dworkGamma p*a * scaled A i j = ratio p i j * (a * A i j) := by
  have hg := gamma_nz p
  have hn := ladder_ne p i
  rw [scaled,ratio]
  field_simp

theorem higher (i j : ℕ) : (j+1:ℂ_[p]) * scaled A i (j+1) = ratio p i j * A i (j+1) := by
  have hg := gamma_nz p
  have hn := ladder_ne p i
  rw [scaled,ratio,← mul_assoc,← mul_div_assoc,ladder_succ]
  field_simp

theorem lower (i j : ℕ) : (i+1:ℂ_[p]) * scaled A i j = ratio p (i+1) j * A i j := by
  have hg := gamma_nz p
  have hn := ladder_ne p i
  have hm := ladder_ne p (i+1)
  rw [scaled,ratio]
  field_simp
  linear_combination ladder p j * A i j * ladder_succ p i

theorem right_rec {N M : ℕ} (hM : N ≤ M)
    (h1 : ∀ i < N, ∀ j < N, A i (j+1) + a * A i j = ket p i j)
    (hz : M = N → ∀ i < N, A i M = 0) :
    clamp M N (grad a) * band N M (scaled A) = trim p N := by
  apply Between.corner ((band_between ..).compose (clamp_between ..)) (between_trim ..)
  intro i hi j hj
  rw [grad_after a (band_between ..) i hj,band_at,band_at,
    trim_ket,ite_eq_left hi]
  have he : (if i < N ∧ j + 1 < M then scaled A i (j+1) else 0) = scaled A i (j+1) := by
    split
    next => rfl
    next h => rw [show j+1 = M by omega,scaled,hz (by omega) i hi,mul_zero]
  rw [he,ite_eq_left ⟨hi,hj.trans_le hM⟩,higher,same_idx,← mul_add,h1 _ hi _ hj,ratio_eq]

def initTerm (f : ℕ → ℂ_[p]) (i j : ℕ) : ℂ_[p] := if i = 0 then ladder p j * f j else 0

theorem left_rec {N M : ℕ} (f : ℕ → ℂ_[p])
    (h0 : ∀ j < M, a * A 0 j + f j = ket p 0 j)
    (h1 : ∀ i, i+1 < M → ∀ j < M, A i j + a * A (i+1) j = ket p (i+1) j)
    (hz : ∀ i, N ≤ i → i < M → ∀ j < M, A i j = 0) :
    band N M (scaled A) * clamp M N (grad a) + band M M (initTerm f) = trim p M := by
  apply Between.corner (((clamp_between ..).compose (band_between ..)).add (band_between ..))
    (between_trim ..)
  intro i hi j hj
  have hd (k : ℕ) (hk : k < M) : band N M (scaled A) (ket p k) j = scaled A k j := by
    rw [band_at]
    split
    next => rfl
    next h => rw [scaled,hz k (by omega) hk j hj,mul_zero]
  rw [LinearMap.add_apply,Finsupp.add_apply,after_grad a (band_between ..) hi,hd i hi,same_idx,
    band_at _ _ (initTerm f),ite_eq_left ⟨hi,hj⟩,trim_ket,ite_eq_left hi,initTerm]
  cases i with
  | zero =>
    rw [Nat.cast_zero,zero_mul,zero_add,ite_eq_left rfl,ratio,
      show ladder p 0 = 1 by simp [ladder],div_one,← mul_add,h0 _ hj]
    by_cases h : 0 = j
    · subst j;simp [ladder]
    · rw [ket_ne h,mul_zero]
  | succ i =>
    rw [ite_eq_right (Nat.succ_ne_zero _),add_zero,Nat.succ_sub_one,Nat.cast_succ,
      hd _ (by omega),lower,← mul_add,h1 _ hi _ hj,ratio_eq]

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {N M L i j : ℕ}

def rising (a : ℂ_[p]) (i j : ℕ) : ℂ_[p] :=
  if i < j then (-a)^(j-i-1) else 0

def elevate (L : ℕ) (a : ℂ_[p]) : Op p ℕ := band L (L+1) (scaled (rising a))
def flat0 (L : ℕ) (a : ℂ_[p]) : Op p ℕ := band (L+1) (L+1) (initTerm fun j => (-a)^j)

theorem rise_right (a : ℂ_[p]) (i j : ℕ) :
    rising a i (j+1) + a*rising a i j = ket p i j := by
  rw [rising,rising,ket_at]
  rcases lt_trichotomy i j with h|h|h
  · rw [ite_eq_left (by omega),ite_eq_left h,ite_eq_right (h.ne),
      show j+1-i-1 = j-i-1+1 by omega,pow_succ']
    ring
  · subst j; simp
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right h.ne.symm]
    ring

theorem rise_left (a : ℂ_[p]) (i j : ℕ) :
    rising a i j + a*rising a (i+1) j = ket p (i+1) j := by
  cases j with
  | zero => simp [rising,ket_at]
  | succ j => simpa [ket_at,rising,Nat.succ_sub_succ_eq_sub] using rise_right a i j

theorem rise_init (a : ℂ_[p]) (j : ℕ) :
    a * rising a 0 j + (-a)^j = ket p 0 j := by
  cases j with
  | zero => simp [rising,ket_at]
  | succ j =>
    simp [rising,ket_at,pow_succ]
    ring

theorem elevate_right (a : ℂ_[p]) (L : ℕ) :
    clamp (L+1) L (grad a) * elevate L a = trim p L := by
  apply right_rec _ _ (Nat.le_succ _)
  · exact fun i _ j _ => rise_right a i j
  · intro h
    omega

theorem elevate_left (a : ℂ_[p]) (L : ℕ) :
    elevate L a * clamp (L+1) L (grad a) + flat0 L a = trim p (L+1) := by
  apply left_rec
  · exact fun j _ => rise_init a j
  · exact fun i _ j _ => rise_left a i j
  · intro i hi _ j hj
    rw [rising,ite_eq_right (by omega)]

def falling (a : ℂ_[p]) (i j : ℕ) : ℂ_[p] :=
  if j ≤ i then a⁻¹ * (-a⁻¹)^(i-j) else 0

def lessen (L : ℕ) (a : ℂ_[p]) : Op p ℕ := band L L (scaled (falling a))

theorem fall_right {a : ℂ_[p]} (ha : a ≠ 0) (i j : ℕ) :
    falling a i (j+1) + a * falling a i j = ket p i j := by
  rw [falling,falling,ket_at]
  rcases lt_trichotomy i j with h|h|h
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right h.ne]
    ring
  · subst j; simp [ha]
  · rw [ite_eq_left (by omega),ite_eq_left h.le,ite_eq_right h.ne.symm,
      ← mul_assoc a, mul_inv_cancel₀ ha,one_mul,
      show i-j = i-(j+1)+1 by omega,pow_succ']
    ring

theorem fall_left {a : ℂ_[p]} (ha : a ≠ 0) (i j : ℕ) :
    falling a i j + a * falling a (i+1) j = ket p (i+1) j := by
  cases j with
  | zero =>
    simp [falling,ket_at,← mul_assoc a,mul_inv_cancel₀ ha,pow_succ]
    ring
  | succ j => simpa [ket_at,falling,Nat.succ_sub_succ_eq_sub] using fall_right ha i j

theorem lessen_right {a : ℂ_[p]} (ha : a ≠ 0) (L : ℕ) :
    clamp L L (grad a) * lessen L a = trim p L := by
  apply right_rec _ _ le_rfl
  · exact fun i _ j _ => fall_right ha i j
  · intro _ i hi
    rw [falling,ite_eq_right hi.not_ge]

theorem lessen_left {a : ℂ_[p]} (ha : a ≠ 0) (L : ℕ) :
    lessen L a * clamp L L (grad a) = trim p L := by
  have hz : band L L (initTerm (fun _ => (0:ℂ_[p]))) = 0 := by
    apply eq_entry
    intro i j
    simp [band_at,initTerm]
  rw [← add_zero (lessen .. * _),← hz]
  apply left_rec
  · intro j _
    cases j <;> simp [falling,ket_at,ha]
  · exact fun i _ j _ => fall_left ha i j
  · intro i hi hi'
    exact (hi.not_gt hi').elim

def sink (L : ℕ) (a : ℂ_[p]) : Op p ℕ :=
  -band (L+1) L (fun i j => scaled (rising (-a)) j i)

def flat1 (L : ℕ) (a : ℂ_[p]) : Op p ℕ :=
  band (L+1) (L+1) (fun i j => initTerm (fun k => a^k) j i)

def pole (L : ℕ) (a : ℂ_[p]) : Op p ℕ :=
  -clamp L (L+1) (jet (-a))

theorem dual_sink (L : ℕ) (a : ℂ_[p]) : dual (-elevate L (-a)) (sink L a) :=
  (band_dual _ _ _).neg
theorem dual_flat (L : ℕ) (a : ℂ_[p]) : dual (flat0 L (-a)) (flat1 L a) := by
  simpa [flat0,flat1] using band_dual (L+1) (L+1) (initTerm (fun k => (-(-a))^k))
theorem dual_pole (L : ℕ) (a : ℂ_[p]) :
    dual (-clamp (L+1) L (grad (-a))) (pole L a) :=
  (dual_clamp _ _ (dual_jet _)).neg

theorem neg_left (F G : Op p X) : (-F)*G = -(F*G) := rfl
theorem neg_right (F G : Op p X) : F*(-G) = -(F*G) :=
  LinearMap.ext fun x => map_neg F (G x)
theorem neg_both (F G : Op p X) : (-F)*(-G) = F*G := by
  rw [neg_left,neg_right]
  exact LinearMap.ext fun x => neg_neg (F (G x))

theorem sink_left (L : ℕ) (a : ℂ_[p]) :
    sink L a * pole L a = trim p L := by
  have h := (dual_pole L a).mul (dual_sink L a)
  rw [neg_both,elevate_right] at h
  exact h.uniq (trim_dual _ _)

theorem sink_right (L : ℕ) (a : ℂ_[p]) :
    pole L a * sink L a + flat1 L a = trim p (L+1) := by
  have h := ((dual_sink L a).mul (dual_pole L a)).add (dual_flat L a)
  rw [neg_both,elevate_left] at h
  exact h.uniq (trim_dual _ _)

theorem Between.neg {F : Op p ℕ} (hf : Between M N F) : Between M N (-F) := by
  constructor
  · rw [neg_right _ F,hf.1]
  · rw [neg_left F _,hf.2]

theorem pole_between (L : ℕ) (a : ℂ_[p]) : Between L (L+1) (pole L a) :=
  (clamp_between ..).neg

theorem sink_between (L : ℕ) (a : ℂ_[p]) : Between (L+1) L (sink L a) :=
  (band_between ..).neg

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {N M L i j : ℕ}

variable {a : ℂ_[p]} {u : ℕ}

structure Piece (p : ℕ) [Fact p.Prime] where
  m : ℕ
  n : ℕ
  d : Op p ℕ
  h : Op p ℕ
  e : Op p ℕ
  f : Op p ℕ
  boundD : Between m n d
  boundH : Between n m h
  first : h*d + e = trim p m
  last : d*h + f = trim p n

def regular (L : ℕ) (a : ℂ_[p]) : Piece p where
  m := L+1
  n := L
  d := clamp (L+1) L (grad a)
  h := elevate L a
  e := flat0 L a
  f := 0
  boundD := clamp_between ..
  boundH := band_between ..
  first := elevate_left ..
  last := by rw [add_zero,elevate_right]

def invertible (L : ℕ) (a : ℂ_[p]) (ha : a ≠ 0) : Piece p where
  m := L+1
  n := L+1
  d := clamp (L+1) (L+1) (grad a)
  h := lessen (L+1) a
  e := 0
  f := 0
  boundD := clamp_between ..
  boundH := band_between ..
  first := by rw [add_zero,lessen_left ha]
  last := by rw [add_zero,lessen_right ha]

def singular (L : ℕ) (a : ℂ_[p]) : Piece p where
  m := L
  n := L+1
  d := pole L a
  h := sink L a
  e := 0
  f := flat1 L a
  boundD := pole_between ..
  boundH := sink_between ..
  first := by rw [add_zero,sink_left]
  last := sink_right ..

def weight (k : ℕ) (t : ℝ) (ht : 1 ≤ t) (n : ℕ) : PosReal :=
  ⟨t^(n-k),pow_pos (zero_lt_one.trans_le ht) _⟩

theorem wt_lt {t : ℝ} (ht : 1 ≤ t) (k : ℕ) (h : i ≤ j) :
    (weight k t ht i).1 ≤ (weight k t ht j).1 :=
  pow_le_pow_right₀ ht (Nat.sub_le_sub_right h k)

theorem wt_succ {t : ℝ} (ht : 1 ≤ t) (k i : ℕ) :
    (weight k t ht (i+1)).1 ≤ t * (weight k t ht i).1 := by
  change t^_ ≤ t*t^_
  rw [← pow_succ']
  exact pow_le_pow_right₀ ht (by omega)

theorem Cost.neg {X Y : Type} {w : X → PosReal} {v : Y → PosReal} {F : Lin p X Y} {b : ℝ}
    (h : Cost w v F b) : Cost w v (-F) b :=
  ⟨h.pos, fun i => (h.col i).neg⟩

theorem Cost.clamp {D : Op p ℕ} {w : ℕ → PosReal} {c : ℝ}
    (hd : Cost w w D c) (m n : ℕ) : Cost w w (Box.clamp m n D) c := by
  simpa only [Box.clamp,one_mul,mul_one] using
    (((trim_cost p w n).mul hd).mul (trim_cost p w m))

theorem gamma_le (p : ℕ) [Fact p.Prime] : ‖dworkGamma p‖ ≤ 1 := by
  simpa [ladder] using norm_ladder_le p 1

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {N M L i j : ℕ}

variable {a : ℂ_[p]} {u : ℕ}

variable {t : ℝ} (ht : 1 ≤ t) {k : ℕ}

theorem unit_scale (ha : ‖a‖ ≤ 1) : ‖dworkGamma p*a‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (gamma_le _)).trans ha

theorem grad_cost (ha : ‖a‖ ≤ 1) :
    Cost (weight k t ht) (weight k t ht) (grad a) 1 := by
  apply Cost.mk_build zero_le_one
  intro i
  have h0 := wt_lt ht k (Nat.sub_le i 1)
  exact (((Room.basis _ _ _).smul (i:ℂ_[p])).mono
    (mul_le_mul (norm_natCast_padicComplex_le_one p i) h0 (weight k t ht _).2.le zero_le_one)).add
    (((Room.basis _ _ _).smul _).mono
    (mul_le_mul_of_nonneg_right (unit_scale ha) (weight k t ht i).2.le))

theorem jet_cost (ha : ‖a‖ ≤ 1) :
    Cost (weight k t ht) (weight k t ht) (jet a) t := by
  apply Cost.mk_build (zero_le_one.trans ht)
  intro i
  have h0 : ‖(i+1:ℂ_[p])‖ ≤ 1 := by simpa using norm_natCast_padicComplex_le_one p (i+1)
  exact (((Room.basis _ _ _).smul (i+1:ℂ_[p])).mono
    ((mul_le_of_le_one_left (weight k t ht (i+1)).2.le h0).trans (wt_succ ht _ _))).add
    (((Room.basis _ _ _).smul _).mono
    (mul_le_mul_of_nonneg_right ((unit_scale ha).trans ht) (weight k t ht i).2.le))

theorem norm_flat (a : ℂ_[p]) (i j : ℕ) :
    ‖initTerm (fun n => a^n) i j‖ ≤ ‖a‖^j := by
  rw [initTerm]
  split
  next => rw [norm_mul,norm_pow]; exact mul_le_of_le_one_left (by positivity) (norm_ladder_le ..)
  next => rw [norm_zero]; positivity

theorem flat0_cost (ha : ‖a‖ * t ≤ 1) :
    Cost (weight 0 t ht) (weight 0 t ht) (flat0 L a) 1 := by
  apply band_cost zero_le_one
  intro i _ j _
  have h1 := norm_flat (-a) i j
  rw [norm_neg] at h1
  change _ * t^j ≤ 1 * t^i
  have h0 := zero_le_one.trans ht
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans
    (by rw [← mul_pow];exact (pow_le_one₀ (by positivity) ha).trans (one_le_pow₀ ht))

theorem flat1_cost (ha : ‖a‖ ≤ 1) :
    Cost (weight k t ht) (weight k t ht) (flat1 L a) 1 := by
  apply band_cost zero_le_one
  intro i _ j _
  by_cases hj : j = 0
  · subst j
    exact mul_le_mul ((norm_flat a 0 i).trans (pow_le_one₀ (norm_nonneg _) ha))
      (wt_lt ht k (Nat.zero_le i)) (weight k t ht _).2.le zero_le_one
  · rw [initTerm,ite_eq_right hj,norm_zero,zero_mul,one_mul]
    exact (weight ..).2.le

theorem sink_cost (ha : ‖a‖ ≤ 1) (hl : L < p^(u+1)) :
    Cost (weight k t ht) (weight k t ht) (sink L a) ((p:ℝ)^u) := by
  apply Cost.neg
  apply band_cost (by positivity)
  intro i hi j _
  rw [scaled,rising]
  split
  next h =>
    rw [norm_mul,norm_pow,neg_neg]
    apply mul_le_mul _ (wt_lt ht k h.le) (weight k t ht _).2.le (by positivity)
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)).trans
      (interval h (Nat.lt_of_le_of_lt (by omega) hl))
  next => rw [mul_zero,norm_zero,zero_mul];exact mul_nonneg (by positivity) (weight k t ht i).2.le

theorem elevate_cost (ha : ‖a‖ * t ≤ 1) (hl : L < p^(u+1)) :
    Cost (weight 0 t ht) (weight 0 t ht) (elevate L a) ((p:ℝ)^u * t) := by
  have ht' := zero_lt_one.trans_le ht
  apply band_cost (by positivity)
  intro i hi j hj
  rw [scaled,rising]
  change _ * t^j ≤ _ * t^i
  split
  next h =>
    rw [norm_mul,norm_pow,norm_neg]
    have hh := interval h (Nat.lt_of_le_of_lt (by omega) hl)
    calc
      _ ≤ (p:ℝ)^u * ‖a‖^(j-i-1) * t^j := by gcongr
      _ = (p:ℝ)^u * (‖a‖*t)^(j-i-1) * t * t^i := by
        rw [mul_pow]
        have h1 : t^j = t^(j-i-1)*t*t^i := by rw [← pow_succ,← pow_add];congr 1; omega
        rw [h1]; ring
      _ ≤ _ := by
        have he := pow_le_one₀ (mul_nonneg (norm_nonneg _) ht'.le) ha (n:=j-i-1)
        gcongr
        exact mul_le_of_le_one_right (by positivity) he
  next => rw [mul_zero,norm_zero,zero_mul]; positivity

theorem lessen_cost (ha : ‖a‖ = 1) (hl : L < p^u) :
    Cost (weight 0 t ht) (weight 0 t ht) (lessen (L+1) a) ((p:ℝ)^(u+1)) := by
  apply band_cost (by positivity)
  intro i hi j _
  rw [scaled,falling]
  split
  next hj =>
    rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_inv,ha,inv_one,one_pow,one_mul,mul_one]
    exact mul_le_mul (descending (Nat.lt_of_le_of_lt (by omega) hl) _)
      (wt_lt ht 0 hj) (weight ..).2.le (by positivity)
  next => rw [mul_zero,norm_zero,zero_mul];exact mul_nonneg (by positivity) (weight ..).2.le

structure Piece.Control (B : Piece p) (w : ℕ → PosReal) (t c : ℝ) : Prop where
  d : Cost w w B.d t
  h : Cost w w B.h c
  e : Cost w w B.e 1
  f : Cost w w B.f 1

theorem control_regular (ha : ‖a‖ * t ≤ 1) (hl : L < p^(u+1)) :
    (regular L a).Control (weight 0 t ht) t ((p:ℝ)^u * t) := by
  have ha' := (le_mul_of_one_le_right (norm_nonneg _) ht).trans ha
  exact ⟨((grad_cost ht ha').clamp _ _).mono ht,elevate_cost ht ha hl,flat0_cost ht ha,
    Cost.zero zero_le_one⟩

theorem control_unit (ha : ‖a‖ = 1) (hl : L < p^u) :
    (invertible L a (norm_pos_iff.mp (by rw [ha]; norm_num))).Control
      (weight 0 t ht) t ((p:ℝ)^(u+1) * t) := by
  exact ⟨((grad_cost ht ha.le).clamp _ _).mono ht,
    (lessen_cost ht ha hl).mono (le_mul_of_one_le_right (by positivity) ht),
    Cost.zero zero_le_one,Cost.zero zero_le_one⟩

theorem control_pole (ha : ‖a‖ ≤ 1) (hl : L < p^(u+1)) :
    (singular L a).Control (weight k t ht) t ((p:ℝ)^u * t) := by
  have ha' : ‖-a‖ ≤ 1 := by rwa [norm_neg]
  exact ⟨((jet_cost ht ha').clamp _ _).neg,
    (sink_cost ht ha hl).mono (le_mul_of_one_le_right (by positivity) ht),
    Cost.zero zero_le_one,flat1_cost ht ha⟩

def piece (L N : ℕ) (norm : Prop) (a : ℂ_[p]) : Piece p :=
  if norm then singular N a
  else if h : ‖a‖ = 1 then invertible L a (norm_pos_iff.mp (by rw [h];norm_num))
  else regular L a

theorem piece_control (s : Prop) (ha : ‖a‖ ≤ 1)
    (hsmall : ¬s → ‖a‖ < 1 → ‖a‖ * t ≤ 1)
    (hl : L < p^u) (hn : N < p^(u+2)) :
    (piece L N s a).Control (weight (if s then k else 0) t ht) t ((p:ℝ)^(u+1) * t) := by
  rw [piece]
  split
  next => exact control_pole ht ha hn
  next hs =>
    split
    next he => exact control_unit ht he hl
    next he =>
      exact control_regular ht (hsmall hs (lt_of_le_of_ne ha he))
        (hl.trans_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)))

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {I : Type} [LinearOrder I]

abbrev Pos (I : Type) := (I → ℕ) × Finset I
abbrev Grid (p : ℕ) [Fact p.Prime] (I : Type) := Op p (Pos I)

def replace (i : I) (x : Pos I) (k : ℕ) : Pos I := (Function.update x.1 i k, x.2)

def along (i : I) (A : Op p ℕ) : Grid p I :=
  build fun x => change p (replace i x) (A (ket p (x.1 i)))

variable (i : I) (A B : Op p ℕ)

theorem along_at (x : Pos I) :
    along i A (ket p x) = change p (replace i x) (A (ket p (x.1 i))) := build_ket _ _

theorem along_same (x : Pos I) (v : Vec p ℕ) :
    along i A (change p (replace i x) v) = change p (replace i x) (A v) := by
  suffices (along i A).comp (change p (replace i x)) = (change p (replace i x)).comp A from
    DFunLike.congr_fun this v
  apply test
  intro j
  have he : replace i (replace i x j) = replace i x := by funext n; simp [replace]
  rw [LinearMap.comp_apply,change_ket,along_at,he,LinearMap.comp_apply]
  simp [replace]

theorem along_mul : along i (A * B) = along i A * along i B := by
  apply test
  intro x
  rw [mul_apply_eq_comp,along_at,along_at,along_same,mul_apply_eq_comp]

theorem along_add : along i (A + B) = along i A + along i B := by
  apply test
  intro x
  rw [LinearMap.add_apply,along_at,along_at,along_at,LinearMap.add_apply,map_add]

theorem along_trans {i j : I} (hi : i ≠ j) : Commute (along i A) (along j B) := by
  apply test
  intro x
  rw [mul_apply_eq_comp,mul_apply_eq_comp,along_at,along_at,on_each (change p (replace j x)),
    on_each (change p (replace i x)),map_sum,map_sum]
  simp only [map_smul,change_ket,along_at,replace,Function.update_of_ne hi,
    Function.update_of_ne hi.symm]
  conv_lhs =>
    enter [2,k,2]
    rw [on_each]
  conv_rhs =>
    enter [2,k,2]
    rw [on_each]
  simp only [smul_sum,change_ket]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [smul_comm]
  simp only [replace,Function.update_comm hi.symm]

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {I : Type} [LinearOrder I]

variable [Fintype I]

def tag (p : ℕ) [Fact p.Prime] (u : I → ℕ) : Sheet p I →ₗ[ℂ_[p]] Vec p (Pos I) where
  toFun x := ∑ S, x S • ket p (u,S)
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' t x := by simp [smul_sum,smul_smul]

omit [LinearOrder I] in
theorem tag_def (u : I → ℕ) (x : Sheet p I) :
    tag p u x = ∑ S, x S • ket p (u,S) := rfl

theorem tag_single (p : ℕ) [Fact p.Prime] (u : I → ℕ) (S : Finset I) :
    tag p u (Pi.single S 1) = ket p (u,S) := by
  rw [tag_def,sum_eq_single S]
  · simp
  · intro T _ hn; simp [hn]
  · simp

def extra (F : Act p I) : Grid p I :=
  build fun x => tag p x.1 (F (Pi.single x.2 1))

variable (F G : Act p I)

theorem extra_at (u : I → ℕ) (S : Finset I) :
    extra F (ket p (u,S)) = tag p u (F (Pi.single S 1)) := build_ket _ _

theorem extra_tag (u : I → ℕ) (x : Sheet p I) :
    extra F (tag p u x) = tag p u (F x) := by
  suffices (extra F).comp (tag p u) = (tag p u).comp F from DFunLike.congr_fun this x
  apply (Pi.basisFun ℂ_[p] (Finset I)).ext
  intro S
  rw [Pi.basisFun_apply,LinearMap.comp_apply,tag_single,extra_at,LinearMap.comp_apply]

theorem extra_mul : extra (F * G) = extra F * extra G := by
  apply test
  rintro ⟨u,S⟩
  rw [mul_apply_eq_comp,extra_at,extra_at,extra_tag,mul_apply_eq_comp]

theorem extra_neg : extra (-F) = -extra F := by
  apply test
  rintro ⟨u,S⟩
  rw [LinearMap.neg_apply,extra_at,extra_at,LinearMap.neg_apply,map_neg]

theorem extra_comm (i : I) (A : Op p ℕ) :
    Commute (along i A) (extra F) := by
  apply test
  rintro ⟨u,S⟩
  rw [mul_apply_eq_comp,mul_apply_eq_comp,extra_at,tag_def,along_at,
    on_each (change p (replace i (u,S))),map_sum,map_sum]
  simp only [map_smul,change_ket,along_at,replace,extra_at,tag_def]
  conv_lhs =>
    enter [2,k,2]
    rw [on_each]
  simp only [smul_sum,change_ket]
  rw [sum_comm]
  exact sum_congr rfl fun n _ => sum_congr rfl fun _ _ => smul_comm _ _ _

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {I : Type} [LinearOrder I]

variable [Fintype I]

def allWt (w : I → ℕ → PosReal) (x : Pos I) : PosReal :=
  ⟨∏ i, (w i (x.1 i)).1,prod_pos fun i _ => (w i _).2⟩

def rest (w : I → ℕ → PosReal) (x : Pos I) (i : I) :=
  ∏ j ∈ univ.erase i, (w j (x.1 j)).1

variable (w : I → ℕ → PosReal) (x : Pos I) (i : I)

theorem rest_pos : 0 < rest w x i := prod_pos fun _ _ => (w _ _).2

theorem allWt_eq : (allWt w x).1 = rest w x i * (w i (x.1 i)).1 :=
  (prod_erase_mul _ _ (mem_univ i)).symm

theorem allWt_replace (j : ℕ) :
    (allWt w (replace i x j)).1 = rest w x i * (w i j).1 := by
  rw [allWt_eq w _ i]
  simp only [replace,Function.update_self]
  congr 1
  exact prod_congr rfl fun k hk => by simp [Function.update_of_ne (mem_erase.mp hk).1]

variable {A : Op p ℕ} {F : Act p I} {c : ℝ}

theorem along_cost (ha : Cost (w i) (w i) A c) : Cost (allWt w) (allWt w) (along i A) c := by
  refine ⟨ha.pos, fun y => ?_⟩
  rw [along_at,allWt_eq w y i, mul_left_comm]
  exact (Cost.rename p (replace i y) (rest_pos w y i).le
    (fun j => (allWt_replace w y i j).le)).act (ha.col (y.1 i))

omit [LinearOrder I] in
theorem tag_room (u : I → ℕ) (z : Sheet p I) :
    Room (allWt w) (tag p u z) (‖z‖ * (allWt w (u,∅)).1) := by
  rw [tag_def]
  refine Room.sum _ _ (mul_nonneg (norm_nonneg _) (allWt ..).2.le) fun s _ => ?_
  exact ((Room.basis _ _ _).smul _).mono
    (mul_le_mul_of_nonneg_right (norm_le_pi_norm z s) (allWt w (u,s)).2.le)

theorem extra_cost (hf : short F) : Cost (allWt w) (allWt w) (extra F) 1 := by
  refine ⟨zero_le_one, ?_⟩
  rintro ⟨u,S⟩
  rw [extra_at]
  have hx : ‖(Pi.single S 1 : Sheet p I)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun T => ?_
    by_cases h : T = S <;> simp [h]
  exact (tag_room w u _).mono (mul_le_mul_of_nonneg_right ((hf _).trans hx) (allWt w (u,S)).2.le)

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {I : Type} [LinearOrder I]

variable [Fintype I]

variable {i j : I} {A B : Op p ℕ} {F G : Act p I}

def step (i : I) (A : Op p ℕ) (F : Act p I) : Grid p I := along i A * extra F

theorem step_mul (i : I) (A B : Op p ℕ) (F G : Act p I) :
    step i A F * step i B G = step i (A*B) (F*G) := by
  rw [step,step,step,along_mul,extra_mul,mul_assoc,← mul_assoc (extra F),
    ← (extra_comm F i B).eq]
  simp only [mul_assoc]

theorem step_add (i : I) (A B : Op p ℕ) (F : Act p I) :
    step i A F + step i B F = step i (A+B) F := by
  rw [step,step,step,along_add,add_mul]

theorem step_comm (hij : i ≠ j) (hfg : F * G = G * F) :
    step i A F * step j B G = step j B G * step i A F := by
  rw [step,step,mul_assoc,← mul_assoc (extra F),← (extra_comm F j B).eq,
    mul_assoc,← mul_assoc (along i A),← extra_mul,hfg,(along_trans A B hij).eq,
    extra_mul,mul_assoc,← mul_assoc (along i A) (extra G),
    (extra_comm G i A).eq,mul_assoc (extra G),mul_assoc (along j B)]

theorem step_anti (hij : i ≠ j) (hfg : F * G = -(G * F)) :
    step i A F * step j B G = -(step j B G * step i A F) := by
  rw [step,step,mul_assoc,← mul_assoc (extra F),← (extra_comm F j B).eq,
    mul_assoc,← mul_assoc (along i A),← extra_mul,hfg,(along_trans A B hij).eq,
    extra_neg,neg_right,extra_mul,mul_assoc,← mul_assoc (along i A) (extra G),
    (extra_comm G i A).eq,mul_assoc (extra G),mul_assoc (along j B)]

theorem step_cost {w : I → ℕ → PosReal} {c : ℝ} (hA : Cost (w i) (w i) A c) (hF : short F) :
    Cost (allWt w) (allWt w) (step i A F) c := by
  simpa only [step,mul_one] using (along_cost w i hA).mul (extra_cost w hF)

def diag (i : I) (A B : Op p ℕ) : Grid p I :=
  step i A (cut p i * wedge p i) + step i B (wedge p i * cut p i)

theorem diag_cost {w : I → ℕ → PosReal} {c : ℝ} (hA : Cost (w i) (w i) A c)
    (hB : Cost (w i) (w i) B c) :
    Cost (allWt w) (allWt w) (diag i A B) c :=
  (step_cost hA ((cut_short _ i).mul (wedge_short _ i))).add
    (step_cost hB ((wedge_short _ i).mul (cut_short _ i)))

theorem diag_add (i : I) (A B C D : Op p ℕ) :
    diag i A B + diag i C D = diag i (A+C) (B+D) := by
  rw [diag,diag,diag,add_add_add_comm,step_add,step_add]

theorem diag_on (i : I) (A B : Op p ℕ) (x : Pos I) :
    diag i A B (ket p x) = along i (if i ∈ x.2 then B else A) (ket p x) := by
  rcases x with ⟨u,S⟩
  rw [diag,step,step,LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    extra_at,extra_at,mul_apply_eq_comp,mul_apply_eq_comp,wedge_single,cut_single]
  change _ = along i (if i ∈ S then B else A) (ket p (u,S))
  by_cases hs : i ∈ S
  · simp only [ite_eq_left hs,map_zero,zero_add,map_smul,wedge_single,notMem_erase,
      ite_false,insert_erase hs,sgn_erase,smul_smul,sgn_self,one_smul,tag_single]
  · simp only [ite_eq_right hs,map_zero,add_zero,map_smul,cut_single,mem_insert_self,
      ite_true,erase_insert hs,sgn_insert,smul_smul,sgn_self,one_smul,tag_single]

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {I : Type} [LinearOrder I]

variable [Fintype I]

variable {i j : I} {A B : Op p ℕ} {F G : Act p I}

variable (D : I → Piece p)

def riseD (i : I) := step i (D i).d (wedge p i)
def lowerH (i : I) := step i (D i).h (cut p i)
def allowed (i : I) := diag i (trim p (D i).m) (trim p (D i).n)
def remain (i : I) := diag i (D i).e (D i).f
def totalD : Grid p I := ∑ i, riseD D i

omit [Fintype I] in
theorem cw (p : ℕ) [Fact p.Prime] (i : I) :
    cut p i * wedge p i + wedge p i * cut p i = 1 := by
  rw [add_comm,wc,ite_eq_left rfl]

omit [Fintype I] in
theorem wedge_zero (p : ℕ) [Fact p.Prime] (i : I) : wedge p i * wedge p i = 0 := by
  apply LinearMap.ext
  intro x
  funext S
  simp [wedge_def]

omit [Fintype I] in
theorem cyc_wedge (p : ℕ) [Fact p.Prime] (i : I) :
    wedge p i * cut p i * wedge p i = wedge p i := by
  have h := congrArg (fun f => wedge p i * f) (cw p i)
  change wedge p i * (_ + _) = wedge p i * 1 at h
  rw [mul_add,← mul_assoc,← mul_assoc,wedge_zero,zero_mul,add_zero,mul_one] at h
  exact h

theorem rise_anti (h : i ≠ j) :
    riseD D i * riseD D j = -(riseD D j * riseD D i) :=
  step_anti h (ww p i j)

theorem rise_lower (h : i ≠ j) :
    riseD D i * lowerH D j = -(lowerH D j * riseD D i) := by
  apply step_anti h
  exact eq_neg_of_add_eq_zero_left ((wc p _ _).trans (ite_eq_right h))

theorem rise_sq (i : I) : riseD D i * riseD D i = 0 := by
  rw [riseD,step_mul,wedge_zero,step]
  have h0 : extra (0 : Act p I) = 0 := by
    apply test
    rintro ⟨x,S⟩
    simp [extra_at]
  rw [h0,mul_zero]

theorem local_id (i : I) :
    riseD D i * lowerH D i + lowerH D i * riseD D i + remain D i = allowed D i := by
  rw [riseD,lowerH,remain,allowed,add_comm (step .. * _),step_mul,step_mul]
  change diag i _ _ + diag i _ _ = _
  rw [diag_add,(D i).first,(D i).last]

theorem total_id (i : I) :
    totalD D * lowerH D i + lowerH D i * totalD D + remain D i = allowed D i := by
  rw [totalD,sum_mul,mul_sum,← sum_add_distrib,sum_eq_single i]
  · exact local_id D _
  · intro j _ hj
    rw [rise_lower D hj]
    exact LinearMap.ext fun x => neg_add_cancel ((lowerH D i * riseD D j) x)
  · simp

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {I : Type} [LinearOrder I]

variable [Fintype I]

variable {i j : I} {A B : Op p ℕ} {F G : Act p I}

variable (D : I → Piece p)

theorem total_sq : totalD D * totalD D = 0 := by
  have h (s : Finset I) : (∑ i ∈ s, riseD D i) * (∑ i ∈ s, riseD D i) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,add_mul,mul_add,mul_add,rise_sq,ih,zero_add,add_zero,mul_sum,sum_mul,
        ← sum_add_distrib]
      apply sum_eq_zero
      intro j hj
      rw [rise_anti D (ne_of_mem_of_not_mem hj hi).symm]
      exact LinearMap.ext fun x => neg_add_cancel ((riseD D j * riseD D i) x)
  exact h univ

omit [Fintype I] [LinearOrder I] in
theorem act_neg1 (U V : Act p I) : (-U)*V = -(U*V) := rfl

omit [Fintype I] [LinearOrder I] in
theorem act_neg2 (U V : Act p I) : U*(-V) = -(U*V) :=
  LinearMap.ext fun x => map_neg U (V x)

omit [Fintype I] [LinearOrder I] in
theorem twice_act (U : Act p I) : - -U = U := LinearMap.ext fun x => neg_neg (U x)

omit [Fintype I] [LinearOrder I] in
theorem act_pass {L : Act p I} (h : L * F = -(F * L)) (g : L * G = -(G * L)) :
    L * (F * G) = F * G * L := by
  rw [← mul_assoc,h,act_neg1,mul_assoc,g,act_neg2,twice_act,mul_assoc]

theorem step_diag (h : i ≠ j) (A B C : Op p ℕ) :
    step i A (wedge p i) * diag j B C = diag j B C * step i A (wedge p i) := by
  have hw := ww p i j
  have hc : wedge p i * cut p j = -(cut p j * wedge p i) :=
    eq_neg_of_add_eq_zero_left ((wc p _ _).trans (ite_eq_right h))
  rw [diag,mul_add,add_mul,step_comm h (act_pass hc hw),step_comm h (act_pass hw hc)]

theorem step_zero (i : I) (A : Op p ℕ) : step i A 0 = 0 := by
  apply test
  rintro ⟨u,S⟩
  rw [step,mul_apply_eq_comp,extra_at]
  simp

theorem rise_allowed (i : I) : riseD D i * allowed D i = allowed D i * riseD D i := by
  rw [riseD,allowed,diag,mul_add,add_mul,step_mul,step_mul,step_mul,step_mul,
    ← mul_assoc (wedge p i) (cut p i),cyc_wedge,← mul_assoc (wedge p i) (wedge p i),
    wedge_zero,zero_mul,mul_assoc (cut p i) (wedge p i),wedge_zero,mul_zero,
    step_zero,step_zero,add_zero,zero_add,(D i).boundD.1,(D i).boundD.2]

theorem allowed_comm (i : I) : Commute (totalD D) (allowed D i) := by
  show _ * _ = _ * _
  rw [totalD,sum_mul,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · rw [hj,rise_allowed]
  · exact step_diag hj _ _ _

theorem remain_comm (i : I) : Commute (totalD D) (remain D i) := by
  show _ * _ = _ * _
  have hh := (allowed_comm D i).eq
  rw [← total_id D i,mul_add,add_mul,mul_add,add_mul,
    ← mul_assoc (totalD D) (totalD D),total_sq,zero_mul,
    mul_assoc (lowerH D i) (totalD D),total_sq,mul_zero,zero_add,add_zero,
    ← mul_assoc] at hh
  apply LinearMap.ext
  intro x
  have he := DFunLike.congr_fun hh x
  rw [LinearMap.add_apply,LinearMap.add_apply] at he
  exact add_left_cancel he

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {I : Type} [LinearOrder I]

variable [Fintype I]

variable {i j : I} {A B : Op p ℕ} {F G : Act p I}

variable (D : I → Piece p)

def ordered (S : Finset I) (B : I → Grid p I) := (S.sort (· ≤ ·)).foldr (fun i x => B i * x) 1

variable {S : Finset I}

omit [Fintype I] in
theorem ordered_min (B : I → Grid p I) (h : ∀ j ∈ S, i < j) :
    ordered (insert i S) B = B i * ordered S B := by
  rw [ordered,sort_insert _ (fun j hj => (h j hj).le) (fun e => (h i e).false),List.foldr_cons]
  rfl

omit [Fintype I] in
theorem ordered_comm {D : Grid p I} {B : I → Grid p I} (h : ∀ i, Commute D (B i)) :
    Commute D (ordered S B) := by
  induction S using Finset.induction_on_min with
  | empty => simp [ordered]
  | insert i S hi ih => rw [ordered_min B hi]; exact (h i).mul_right ih

omit [Fintype I] in
theorem ordered_cost {w : Pos I → PosReal} {B : I → Grid p I} (h : ∀ i, Cost w w (B i) 1) :
    Cost w w (ordered S B) 1 := by
  induction S using Finset.induction_on_min with
  | empty => simpa [ordered] using Cost.one p w
  | insert i S hi ih =>
    rw [ordered_min B hi]
    simpa only [one_mul] using (h i).mul ih

omit [Fintype I] [LinearOrder I] in
theorem product_identity {U V h A B g d : Grid p I}
    (hh : d*h+h*d+V = U) (hg : d*g+g*d+B = A)
    (ha : Commute d A) (hv : Commute d V) :
    d * (h*A+V*g) + (h*A+V*g)*d + V*B = U*A := by
  rw [mul_add,add_mul,← mul_assoc d h,← mul_assoc d V,hv.eq,mul_assoc V d,mul_assoc h A,
    ← ha.eq,← mul_assoc h d,mul_assoc V g,add_add_add_comm,add_assoc _ (V * _ + _),
    ← mul_add,← mul_add,hg,← add_mul,← add_mul,hh]

def Stable (D : I → Piece p) (H : Grid p I) :=
  ∀ (w : I → ℕ → PosReal) (t c : ℝ), 0 ≤ c → (∀ i, (D i).Control (w i) t c) →
    Cost (allWt w) (allWt w) H c

theorem grid_homotopy (S : Finset I) :
    ∃ H : Grid p I, Stable D H ∧
      totalD D * H + H * totalD D + ordered S (remain D) = ordered S (allowed D) := by
  induction S using Finset.induction_on_min with
  | empty => exact ⟨0,fun _ _ _ hc _ => Cost.zero hc,by simp [ordered]⟩
  | insert i S hi ih =>
    obtain ⟨g,hg',he⟩ := ih
    rw [ordered_min _ hi,ordered_min _ hi]
    refine ⟨_,?_,product_identity (total_id D i) he (ordered_comm (allowed_comm D)) (remain_comm D i)⟩
    intro w t c hc h
    have hg := hg' w t c hc h
    have ha (i : I) : Cost (allWt w) (allWt w) (allowed D i) 1 :=
      diag_cost (trim_cost ..) (trim_cost ..)
    have hr (i : I) : Cost (allWt w) (allWt w) (remain D i) 1 :=
      diag_cost (h i).e (h i).f
    have hh (i : I) : Cost (allWt w) (allWt w) (lowerH D i) c :=
      step_cost (h i).h (cut_short _ _)
    apply Cost.add
    · simpa only [mul_one] using (hh i).mul (ordered_cost (S:=S) ha)
    · simpa only [one_mul] using (hr i).mul hg

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {I : Type} [LinearOrder I]

variable [Fintype I]

variable {i j : I} {A B : Op p ℕ} {F G : Act p I}

theorem axis_entry (i : I) (A : Op p ℕ) (x y : Pos I) :
    along i A (ket p x) y =
      if y = replace i x (y.1 i) then A (ket p (x.1 i)) (y.1 i) else 0 := by
  rw [along_at,on_each,Finsupp.finsetSum_apply,sum_eq_single (y.1 i)]
  · rw [change_ket,Finsupp.smul_apply,smul_eq_mul,ket_at]
    by_cases he : y = replace i x (y.1 i)
    · rw [ite_eq_left he,ite_eq_left he.symm,mul_one]
    · rw [ite_eq_right he,ite_eq_right (Ne.symm he),mul_zero]
  · intro j _ hj
    have hh : replace i x j ≠ y := by
      intro e
      exact hj (by rw [← e];simp [replace])
    rw [change_ket,Finsupp.smul_apply,ket_ne hh,smul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h,zero_smul];rfl

theorem diag_entry (i : I) (A B : Op p ℕ) (x y : Pos I) :
    diag i A B (ket p x) y =
      if y = replace i x (y.1 i) then (if i ∈ x.2 then B else A) (ket p (x.1 i)) (y.1 i)
      else 0 := by
  rw [diag_on,axis_entry]

omit [Fintype I] in
theorem twice_replace (i : I) (x : Pos I) (n m : ℕ) :
    replace i (replace i x n) m = replace i x m := by simp [replace]

omit [Fintype I] in
theorem back (i : I) (x : Pos I) : replace i x (x.1 i) = x := by simp [replace]

theorem slice_entry (i : I) (A B : Op p ℕ) (v : Vec p (Pos I)) (m : ℕ)
    (hv : ∀ x, x.1 i ≠ m → v x = 0) (y : Pos I) :
    diag i A B v y =
      v (replace i y m) * (if i ∈ y.2 then B else A) (ket p m) (y.1 i) := by
  rw [on_each,Finsupp.finsetSum_apply]
  trans ∑ x ∈ insert (replace i y m) v.support, v x * diag i A B (ket p x) y
  · simp only [Finsupp.smul_apply,smul_eq_mul]
    refine sum_subset (subset_insert ..) fun x _ hx => ?_
    rw [Finsupp.notMem_support_iff.mp hx,zero_mul]
  rw [sum_eq_single_of_mem _ (mem_insert_self ..)]
  · rw [diag_entry,twice_replace,back,ite_eq_left rfl]
    simp only [replace,Function.update_self]
    rfl
  · intro x _ hx
    rw [diag_entry]
    split
    next h =>
      have h1 : x.1 i ≠ m := by
        intro e
        apply hx
        calc
          x = replace i x (x.1 i) := (back i x).symm
          _ = replace i (replace i x (y.1 i)) m := by rw [twice_replace,e]
          _ = replace i y m := by rw [← h]
      rw [hv x h1,zero_mul]
    next => rw [mul_zero]

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {I : Type} [LinearOrder I]

variable [Fintype I]

variable {i j : I} {A B : Op p ℕ} {F G : Act p I}

variable (E F' : I → Op p ℕ)

def parts (E G : I → Op p ℕ) (i : I) := diag i (E i) (G i)

def coeff (E G : I → Op p ℕ) (x y : Pos I) (i : I) :=
  (if i ∈ y.2 then G i else E i) (ket p (x.1 i)) (y.1 i)

def agrees (S : Finset I) (x y : Pos I) :=
  x.2 = y.2 ∧ ∀ i ∉ S, x.1 i = y.1 i

omit [Fintype I] [LinearOrder I] in
theorem agrees_none (x y : Pos I) : agrees ∅ x y ↔ x = y := by
  simp only [agrees,notMem_empty,not_false_eq_true,true_implies]
  exact ⟨fun h => Prod.ext (funext h.2) h.1,fun h => by rw [h];simp⟩

omit [Fintype I] in
theorem agrees_one (S : Finset I) (i : I) (x y : Pos I) :
    agrees S x (replace i y (x.1 i)) ↔ agrees (insert i S) x y := by
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨h,fun j hj => ?_⟩
    have he : j ≠ i := fun e => hj (e.symm ▸ mem_insert_self ..)
    simpa only [replace,Function.update_of_ne he] using h' j (fun e => hj (mem_insert_of_mem e))
  · rintro ⟨h,h'⟩
    refine ⟨h,fun j hj => ?_⟩
    by_cases he : j = i
    · simp [he,replace]
    · simpa [replace,he] using h' j (by simp [he,hj])

theorem ordered_entry (S : Finset I) (x y : Pos I) :
    ordered S (parts E F') (ket p x) y =
      if agrees S x y then ∏ j ∈ S, coeff E F' x y j else 0 := by
  induction S using Finset.induction_on_min generalizing y with
  | empty => simp [ordered,ket_at,agrees_none]
  | insert i S hi ih =>
    have hn : i ∉ S := fun h => (hi i h).false
    have hv (z : Pos I) (hz : z.1 i ≠ x.1 i) :
        ordered S (parts E F') (ket p x) z = 0 := by
      rw [ih,ite_eq_right (fun e => hz (e.2 i hn).symm)]
    rw [ordered_min _ hi,mul_apply_eq_comp,parts,slice_entry _ _ _ _ _ hv,ih,prod_insert hn]
    have hh : ∏ j ∈ S, coeff E F' x (replace i y (x.1 i)) j = ∏ j ∈ S, coeff E F' x y j := by
      refine prod_congr rfl fun j hj => ?_
      simp only [coeff,replace,Function.update_of_ne (hi j hj).ne.symm]
      rfl
    rw [hh]
    simp only [agrees_one]
    split
    · exact mul_comm _ (coeff E F' x y i)
    · rw [zero_mul]

theorem full_entry (x y : Pos I) :
    ordered univ (parts E F') (ket p x) y =
      if x.2 = y.2 then ∏ j, coeff E F' x y j else 0 := by
  rw [ordered_entry]
  simp [agrees]

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {I : Type} [LinearOrder I]

variable [Fintype I]

variable {i j : I} {A B : Op p ℕ} {F G : Act p I}

variable (D : I → Piece p)

def within (x : Pos I) : Prop := ∀ i, x.1 i < (if i ∈ x.2 then (D i).n else (D i).m)
def clip := ordered univ (allowed D)
def left := ordered univ (remain D)

theorem clip_ket (x : Pos I) :
    clip D (ket p x) = if within D x then ket p x else 0 := by
  apply Finsupp.ext
  intro y
  let E := fun i => trim p (D i).m
  let G := fun i => trim p (D i).n
  change ordered univ (parts E G) (ket p x) y = _
  rw [full_entry]
  by_cases he : x = y
  · subst y
    rw [ite_eq_left rfl]
    split
    next hw =>
      rw [ket_at,ite_eq_left rfl]
      refine prod_eq_one fun i _ => ?_
      have hh := hw i
      rw [coeff]
      dsimp only [E,G]
      by_cases hj : i ∈ x.2 <;> simp only [hj,ite_true,ite_false] at hh ⊢ <;>
        rw [trim_ket,ite_eq_left hh,ket_at,ite_eq_left rfl]
    next hw =>
      unfold within at hw
      push Not at hw
      obtain ⟨i,hi⟩ := hw
      change _ = 0
      apply prod_eq_zero (mem_univ i)
      rw [coeff]
      dsimp only [E,G]
      by_cases hj : i ∈ x.2 <;> simp only [hj,ite_true,ite_false] at hi ⊢ <;> rw [trim_ket,ite_eq_right (not_lt_of_ge hi)] <;> rfl
  have hz : ket p x y = 0 := ket_ne he
  have hh : (if within D x then ket p x else 0) y = 0 := by split <;> first | exact hz | rfl
  rw [hh]
  split
  next hs =>
    have hn : ¬ ∀ i, x.1 i = y.1 i := fun h => he (Prod.ext (funext h) hs)
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    apply prod_eq_zero (mem_univ i)
    rw [coeff]
    split <;> simp [E,G,trim_eval,ket_ne hi]
  next => rfl

theorem clip_entry (x : Vec p (Pos I)) (y : Pos I) :
    clip D x y = if within D y then x y else 0 := by
  rw [on_each,Finsupp.finsetSum_apply,sum_eq_single y]
  · rw [clip_ket,Finsupp.smul_apply,smul_eq_mul]
    split <;> simp [ket]
  · intro z _ hz
    rw [clip_ket]
    split <;> simp [Finsupp.smul_apply,ket_ne hz]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h,zero_smul];rfl

theorem clip_sq : clip D * clip D = clip D := by
  apply test
  intro i
  rw [mul_apply_eq_comp,clip_ket]
  split
  next hi => rw [clip_ket,ite_eq_left hi]
  next => rw [map_zero]

theorem clip_comm : Commute (totalD D) (clip D) := ordered_comm (allowed_comm D)

theorem clip_cost (w : I → ℕ → PosReal) : Cost (allWt w) (allWt w) (clip D) 1 :=
  ordered_cost (fun _ => diag_cost (trim_cost ..) (trim_cost ..))

end TgfqtLongProof.Polar.Box
end

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {I : Type} [LinearOrder I]

variable [Fintype I]

variable {L N : ℕ}

structure Chart (p : ℕ) [Fact p.Prime] (I : Type) where
  S : Finset I
  a : I → ℂ_[p]
  ha : ∀ i, ‖a i‖ ≤ 1
  L : ℕ
  N : ℕ

namespace Chart
variable (C : Chart p I)

def D (i : I) := piece C.L C.N (i ∈ C.S) (C.a i)
def live := ∀ i ∉ C.S, ‖C.a i‖ ≠ 1
def ref : Pos I := (0,C.S)
def rem := left C.D
def d := totalD C.D
def q := clip C.D

def elem (x y : Pos I) := coeff (fun i => (C.D i).e) (fun i => (C.D i).f) x y

theorem rem_entry (x y : Pos I) :
    C.rem (ket p x) y = if x.2 = y.2 then ∏ i, C.elem x y i else 0 :=
  full_entry ..

theorem outside (x y : Pos I) (h : y.2 ≠ C.S) : C.rem (ket p x) y = 0 := by
  rw [rem_entry]
  split
  next =>
    have hh : ∃ i, ¬ (i ∈ y.2 ↔ i ∈ C.S) := by
      by_contra! hg
      exact h (Finset.ext hg)
    obtain ⟨i,hi⟩ := hh
    refine prod_eq_zero (mem_univ i) ?_
    rw [elem,coeff,D,piece]
    by_cases hs : i ∈ C.S
    · have hy : i ∉ y.2 := by tauto
      rw [ite_eq_left hs,ite_eq_right hy]
      rfl
    · have hy : i ∈ y.2 := by tauto
      rw [ite_eq_right hs,ite_eq_left hy]
      split <;> rfl
  next => rfl

theorem extinct (hl : ¬C.live) : C.rem = 0 := by
  unfold live at hl
  push Not at hl
  obtain ⟨i,hi,hv⟩ := hl
  apply eq_entry
  intro x y
  change C.rem (ket p x) y = 0
  rw [rem_entry]
  split
  next =>
    refine prod_eq_zero (mem_univ i) ?_
    rw [elem,coeff,D,piece,ite_eq_right hi,dite_eq_left hv]
    split <;> rfl
  next => rfl

theorem rem_off (x : Pos I) (h : x.2 ≠ C.S) : C.rem (ket p x) = 0 := by
  apply Finsupp.ext
  intro y
  by_cases he : x.2 = y.2
  · exact C.outside _ _ (he.symm ▸ h)
  rw [rem_entry,ite_eq_right he];rfl

def part (b : ℂ_[p]) (n k : ℕ) := if k ≤ n then ladder p k * b^k else 0

theorem part0 (b : ℂ_[p]) (n : ℕ) : part b n 0 = 1 := by simp [part,ladder]

def row (i : I) (n : ℕ) : ℂ_[p] :=
  if i ∈ C.S then part (C.a i) C.N n else ket p 0 n

def col (i : I) (n : ℕ) : ℂ_[p] :=
  if i ∈ C.S then ket p 0 n else part (-C.a i) C.L n

omit [Fintype I] in
theorem atom (hl : C.live) (x y : Pos I) (hy : y.2 = C.S) (i : I) :
    C.elem x y i = C.row i (x.1 i) * C.col i (y.1 i) := by
  rw [elem,coeff,hy,row,col,D,piece]
  by_cases hi : i ∈ C.S
  · rw [ite_eq_left hi,ite_eq_left hi,ite_eq_left hi,ite_eq_left hi]
    change flat1 C.N (C.a i) (ket p (x.1 i)) (y.1 i) = _
    rw [flat1,band_at,initTerm,part,ket_at]
    by_cases h : y.1 i = 0
    · simp [h]
    simp [h,Ne.symm h]
  · rw [ite_eq_right hi,dite_eq_right (hl i hi),ite_eq_right hi,ite_eq_right hi,ite_eq_right hi]
    change flat0 C.L (C.a i) (ket p (x.1 i)) (y.1 i) = _
    rw [flat0,band_at,initTerm,part,ket_at]
    by_cases h : x.1 i = 0
    · simp [h]
    simp [h,Ne.symm h]

end Chart

end TgfqtLongProof.Polar.Box

end

end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {I : Type} [LinearOrder I]

variable [Fintype I]

variable {L N : ℕ}

namespace Chart
variable (C : Chart p I)

def seed := C.rem (ket p C.ref)
def read : Vec p (Pos I) →ₗ[ℂ_[p]] ℂ_[p] := (Finsupp.lapply C.ref).comp C.rem

theorem read_def (x : Vec p (Pos I)) : C.read x = C.rem x C.ref := rfl

omit [Fintype I] in
theorem row0 (i : I) : C.row i 0 = 1 := by simp [row,part0,ket]

omit [Fintype I] in
theorem col0 (i : I) : C.col i 0 = 1 := by simp [col,part0,ket]

theorem value_in (hl : C.live) (x y : Pos I) (hx : x.2 = C.S) (hy : y.2 = C.S) :
    C.rem (ket p x) y = (∏ i, C.row i (x.1 i)) * ∏ i, C.col i (y.1 i) := by
  rw [rem_entry,ite_eq_left (hx.trans hy.symm)]
  simp_rw [atom C hl x y hy]
  exact prod_mul_distrib

theorem seed_in (hl : C.live) (y : Pos I) (hy : y.2 = C.S) :
    C.seed y = ∏ i, C.col i (y.1 i) := by
  rw [seed,value_in C hl _ _ rfl hy]
  simp [ref,row0]

theorem read_in (hl : C.live) (x : Pos I) (hx : x.2 = C.S) :
    C.read (ket p x) = ∏ i, C.row i (x.1 i) := by
  rw [read_def,value_in C hl _ _ hx rfl]
  simp [ref,col0]

theorem base_in (hl : C.live) : C.seed C.ref = 1 := by
  rw [seed_in C hl _ rfl]
  simp [ref,col0]

theorem rank (x : Vec p (Pos I)) :
    C.rem x = C.read x • C.seed := by
  suffices C.rem = C.read.smulRight C.seed from DFunLike.congr_fun this x
  apply test
  intro u
  rw [LinearMap.smulRight_apply]
  by_cases hl : C.live
  · by_cases hx : u.2 = C.S
    · apply Finsupp.ext
      intro v
      rw [Finsupp.smul_apply,smul_eq_mul]
      by_cases hy : v.2 = C.S
      · rw [value_in C hl u v hx hy,read_in C hl u hx,seed_in C hl v hy]
      rw [C.outside _ _ hy,seed,C.outside _ _ hy,mul_zero]
    rw [read_def,rem_off C _ hx,Finsupp.zero_apply,zero_smul]
  rw [C.extinct hl,seed,C.extinct hl,LinearMap.zero_apply,LinearMap.zero_apply,smul_zero]

theorem seed_orth (hl : C.live) (x : Pos I) (hx : x ≠ C.ref) :
    C.seed x * C.read (ket p x) = 0 := by
  by_cases h : x.2 = C.S
  · rw [seed_in C hl _ h,read_in C hl _ h,← prod_mul_distrib]
    have hn : ∃ i, x.1 i ≠ 0 := by
      by_contra! he
      exact hx (Prod.ext (funext he) h)
    obtain ⟨i,hi⟩ := hn
    apply prod_eq_zero (mem_univ i)
    rw [row,col]
    split
    next => rw [ket_ne (Ne.symm hi),zero_mul]
    next => rw [ket_ne (Ne.symm hi),mul_zero]
  rw [seed,C.outside _ _ h,zero_mul]

theorem read_seed (hl : C.live) : C.read C.seed = 1 := by
  rw [on_each C.read,sum_eq_single C.ref]
  · have he : C.read (ket p C.ref) = 1 := C.base_in hl
    rw [he,C.base_in hl,one_smul]
  · exact fun x _ hx => C.seed_orth hl x hx
  · intro h
    have h0 := Finsupp.notMem_support_iff.mp h
    rw [base_in C hl] at h0
    exact (one_ne_zero h0).elim

theorem fixed : C.rem C.seed = C.seed := by
  by_cases h : C.live
  · rw [rank,read_seed C h,one_smul]
  · simp [seed,C.extinct h]

end Chart

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {I : Type} [LinearOrder I]

variable [Fintype I]

variable {L N : ℕ}

namespace Chart
variable (C : Chart p I)

theorem read_away (x : Pos I) (hx : x.2 ≠ C.S) :
    C.read (ket p x) = 0 := by rw [read_def,rem_off C _ hx];rfl

theorem read_move (i : I) (x : Pos I) (hx : x.2 ≠ C.S) (v : Vec p ℕ) :
    C.read (change p (replace i x) v) = 0 := by
  rw [on_each (change p _),map_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [change_ket,map_smul,read_away C (replace i x j) hx,smul_zero]

theorem read_deriv_ref : C.read (C.d (ket p C.ref)) = 0 := by
  rw [d,totalD,LinearMap.sum_apply,map_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [riseD,step,mul_apply_eq_comp,ref,extra_at,wedge_single]
  split
  next => simp
  next h =>
    rw [map_smul,tag_single,map_smul,map_smul,along_at]
    have he : insert i C.S ≠ C.S := fun e => h (e ▸ mem_insert_self ..)
    rw [read_move C i _ he,smul_zero]

theorem seed_closed : C.d C.seed = 0 := by
  have hh : Commute C.d C.rem := ordered_comm (remain_comm C.D)
  change (C.d * C.rem) (ket p C.ref) = 0
  rw [hh.eq,mul_apply_eq_comp,rank,read_deriv_ref,zero_smul]

theorem read_d (x : Vec p (Pos I)) : C.read (C.d x) = 0 := by
  have hh : Commute C.d C.rem := ordered_comm (remain_comm C.D)
  rw [read_def,← mul_apply_eq_comp,← hh.eq,mul_apply_eq_comp,rank,map_smul,seed_closed,smul_zero]
  rfl

theorem off_support (x : Pos I) (hx : x ∈ C.seed.support) : x.2 = C.S := by
  by_contra h
  exact (Finsupp.mem_support_iff.mp hx) (C.outside C.ref _ h)

theorem inside (hl : C.live) (x : Pos I) (hx : x ∈ C.seed.support) (i : I) :
    if i ∈ C.S then x.1 i = 0 else x.1 i ≤ C.L := by
  have h := Finsupp.mem_support_iff.mp hx
  rw [seed_in C hl x (C.off_support x hx)] at h
  have hu := (prod_ne_zero_iff.mp h i (mem_univ _))
  rw [col] at hu
  split
  next hi =>
    rw [ite_eq_left hi] at hu
    exact (by_contra fun e => hu (ket_ne (Ne.symm e)))
  next hi =>
    rw [ite_eq_right hi,part] at hu
    exact (by_contra fun e => hu (ite_eq_right e))

theorem seed_clip : C.q C.seed = C.seed := by
  apply Finsupp.ext
  intro x
  rw [q,clip_entry]
  split
  next => rfl
  next hw =>
    symm
    by_contra hn
    have hx := Finsupp.mem_support_iff.mpr hn
    have hl : C.live := by
      by_contra he
      apply hn
      rw [seed,C.extinct he];rfl
    apply hw
    intro i
    have hh := C.inside hl x hx i
    rw [C.off_support x hx,D,piece]
    by_cases hi : i ∈ C.S
    · rw [ite_eq_left hi] at hh
      rw [ite_eq_left hi,ite_eq_left hi,hh]
      exact Nat.succ_pos _
    · rw [ite_eq_right hi] at hh
      rw [ite_eq_right hi,dite_eq_right (hl i hi),ite_eq_right hi]
      exact Nat.lt_succ_of_le hh

theorem read_clip (x : Vec p (Pos I)) : C.read (C.q x) = C.read x := by
  suffices C.read.comp C.q = C.read from DFunLike.congr_fun this x
  apply test
  intro y
  rw [LinearMap.comp_apply,q,clip_ket]
  split
  next => rfl
  next hy =>
    rw [map_zero]
    symm
    by_cases hl : C.live
    · by_cases he : y.2 = C.S
      · rw [read_in C hl y he]
        unfold within at hy
        push Not at hy
        obtain ⟨i,hi⟩ := hy
        refine prod_eq_zero (mem_univ i) ?_
        rw [he,D,piece] at hi
        rw [row]
        by_cases hh : i ∈ C.S
        · rw [ite_eq_left hh,ite_eq_left hh] at hi
          change C.N+1 ≤ _ at hi
          rw [ite_eq_left hh,part,ite_eq_right (by omega)]
        · rw [ite_eq_right hh,dite_eq_right (hl i hh),ite_eq_right hh] at hi
          change C.L+1 ≤ _ at hi
          rw [ite_eq_right hh,ket_ne (by omega)]
      exact C.read_away _ he
    · rw [read_def,C.extinct hl];rfl

end Chart

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {I : Type} [LinearOrder I]

variable [Fintype I]

variable {L N : ℕ}

namespace Chart
variable (C : Chart p I)

variable {t ρ : ℝ} {u k : ℕ} (ht : 1 ≤ t)

def bump (k : ℕ) (i : I) := if i ∈ C.S then k else 0

def height (k : ℕ) (x : Pos I) := ∑ i, (x.1 i - C.bump k i)

def wt (k : ℕ) (ht : 1 ≤ t) := fun i => weight (C.bump k i) t ht

def W (k : ℕ) (ht : 1 ≤ t) := allWt (C.wt k ht)

theorem W_eq (k : ℕ) (x : Pos I) : (C.W k ht x).1 = t^(C.height k x) := by
  rw [height,← Finset.prod_pow_eq_pow_sum]
  rfl

theorem W_zero (k : ℕ) : (C.W k ht C.ref).1 = 1 := by
  rw [W_eq]
  simp [height,ref]

def regularAt (u : ℕ) (t : ℝ) :=
  C.L < p^u ∧ C.N < p^(u+2) ∧
    (∀ i ∉ C.S, ‖C.a i‖ < 1 → ‖C.a i‖ * t ≤ 1)

omit [Fintype I] in
theorem good_piece (h : C.regularAt u t) (i : I) :
    (C.D i).Control (C.wt k ht i) t ((p:ℝ)^(u+1)*t) :=
  by
    have he := piece_control (k:=k) ht (i ∈ C.S) (C.ha i) (h.2.2 i) h.1 h.2.1
    by_cases h' : i ∈ C.S <;> simpa [D,wt,bump,h'] using he

theorem rem_cost (h : C.regularAt u t) :
    Cost (C.W k ht) (C.W k ht) C.rem 1 :=
  ordered_cost (fun i => diag_cost (C.good_piece ht h i).e (C.good_piece ht h i).f)

theorem seed_cost (h : C.regularAt u t) : Room (C.W k ht) C.seed 1 := by
  have hh := (C.rem_cost (k:=k) ht h).col C.ref
  rw [C.W_zero,one_mul] at hh
  exact hh

theorem read_cost (h : C.regularAt u t) {b : ℝ} {x : Vec p (Pos I)}
    (hx : Room (C.W k ht) x b) : ‖C.read x‖ ≤ b := by
  have hh := ((C.rem_cost ht h).act hx).entry C.ref
  rw [C.W_zero,mul_one,one_mul] at hh
  exact hh

theorem beyond (x : Pos I) (hx : ¬within C.D x) (hk : k+C.L ≤ C.N) :
    C.L ≤ C.height k x := by
  unfold within at hx
  push Not at hx
  obtain ⟨i,hi⟩ := hx
  refine le_trans ?_ (single_le_sum (f:=fun j => x.1 j - C.bump k j)
    (fun _ _ => Nat.zero_le _) (mem_univ i))
  rw [D,piece] at hi
  rw [bump]
  by_cases h : i ∈ C.S
  · rw [ite_eq_left h] at hi ⊢
    simp only [singular] at hi
    split at hi <;> omega
  · rw [ite_eq_right h] at hi ⊢
    by_cases hh : ‖C.a i‖ = 1 <;> by_cases hv : i ∈ x.2 <;>
      simp only [hh,hv,dite_true,dite_false,ite_true,ite_false,regular,invertible] at hi <;> omega

end Chart

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {I : Type} [LinearOrder I]

variable [Fintype I]

variable {L N : ℕ}

namespace Chart
variable (C : Chart p I)

variable {t ρ : ℝ} {u k : ℕ} (ht : 1 ≤ t)

def small (ρ : ℝ) := ∀ i ∉ C.S, ‖C.a i‖ < 1 → ‖C.a i‖ ≤ ρ

omit [Fintype I] in
theorem col_bound (hl : C.live) (h : C.small ρ) (hρ : 0 ≤ ρ)
    (i : I) (n : ℕ) : ‖C.col i n‖ ≤ ρ^n := by
  by_cases hn : n = 0
  · simp [hn,col0]
  rw [col]
  split
  next => rw [ket_ne (Ne.symm hn),norm_zero];positivity
  next hi =>
    rw [part]
    split
    next =>
      rw [norm_mul,norm_pow,norm_neg]
      exact (mul_le_of_le_one_left (by positivity) (norm_ladder_le ..)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (h i hi ((C.ha i).lt_of_ne (hl i hi))) _)
    next => rw [norm_zero];positivity

theorem seed_close (hl : C.live) (h : C.small ρ) (hρ : 0 ≤ ρ) (hr : ρ*t ≤ 1) :
    Room (C.W k ht) (C.seed - ket p C.ref) (ρ*t) := by
  have ht' : 0 ≤ t := zero_le_one.trans ht
  have h₀ := mul_nonneg hρ ht'
  refine ⟨h₀, fun x => ?_⟩
  rw [Finsupp.sub_apply,W_eq]
  by_cases hx : x = C.ref
  · subst x
    simpa [base_in C hl,ket] using h₀
  rw [ket_ne (Ne.symm hx),sub_zero]
  by_cases hs : x ∈ C.seed.support
  · have he := C.off_support x hs
    have hn : ∃ i, x.1 i ≠ 0 := by
      by_contra! hf
      exact hx (Prod.ext (funext hf) he)
    obtain ⟨i,hi⟩ := hn
    let d := ∑ j, x.1 j
    have hd : 1 ≤ d := le_trans (Nat.one_le_iff_ne_zero.mpr hi)
      (single_le_sum (f:=x.1) (fun _ _ => Nat.zero_le _) (mem_univ i))
    have hh : C.height k x ≤ d := sum_le_sum fun _ _ => Nat.sub_le ..
    rw [seed_in C hl _ he,norm_prod]
    calc
      _ ≤ ρ^d * t^d := by
        refine mul_le_mul ?_ (pow_le_pow_right₀ ht hh) (by positivity) (by positivity)
        dsimp only [d]
        rw [← prod_pow_eq_pow_sum]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => C.col_bound hl h hρ j _
      _ ≤ _ := by
        rw [← mul_pow]
        simpa using pow_le_pow_of_le_one h₀ hr hd
  rw [Finsupp.notMem_support_iff.mp hs,norm_zero,zero_mul]
  exact h₀

end Chart

end TgfqtLongProof.Polar.Box
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar.Box

variable {p : ℕ} [Fact p.Prime]

variable {X Y Z J : Type}

variable {I : Type} [LinearOrder I]

variable [Fintype I]

variable {L N : ℕ}

namespace Chart
variable (C : Chart p I)

variable {t ρ : ℝ} {u k : ℕ} (ht : 1 ≤ t)

def discard : Grid p I := C.q - C.rem

theorem q_sq : C.q * C.q = C.q := clip_sq _
theorem qd : Commute C.d C.q := clip_comm _
theorem rd : Commute C.d C.rem := ordered_comm (remain_comm C.D)
theorem ed : Commute C.d C.discard := by
  rw [discard]
  exact Commute.sub_right (R:=Grid p I) C.qd C.rd

theorem q_rem : C.q * C.rem = C.rem := by
  apply LinearMap.ext
  intro x
  rw [mul_apply_eq_comp,rank,map_smul,C.seed_clip]

theorem rem_q : C.rem * C.q = C.rem := by
  apply LinearMap.ext
  intro x
  rw [mul_apply_eq_comp,rank,read_clip,rank C x]

theorem rem_sq : C.rem * C.rem = C.rem := by
  apply LinearMap.ext
  intro x
  rw [mul_apply_eq_comp,rank C x,map_smul,C.fixed]

theorem discard_sq : C.discard * C.discard = C.discard := by
  rw [discard,mul_sub (α:=Grid p I),sub_mul (α:=Grid p I),sub_mul (α:=Grid p I),q_sq,rem_q,q_rem,rem_sq,sub_self (G:=Grid p I),sub_zero (G:=Grid p I)]

theorem q_cost : Cost (C.W k ht) (C.W k ht) C.q 1 := clip_cost ..

theorem discard_cost (h : C.regularAt u t) :
    Cost (C.W k ht) (C.W k ht) C.discard 1 :=
  (C.q_cost ht).sub (C.rem_cost ht h)

structure Retract (H : Grid p I) : Prop where
  chain : C.d * H + H * C.d + C.rem = C.q
  range_h : C.q * H = H
  source_h : H * C.q = H
  kill : H C.seed = 0
  miss : C.rem * H = 0
  control : ∀ {t : ℝ} {u k : ℕ} (ht : 1 ≤ t), C.regularAt u t →
    Cost (C.W k ht) (C.W k ht) H ((p:ℝ)^(u+1)*t)

theorem deformation : ∃ H, C.Retract H := by
  obtain ⟨H,hH,he⟩ := grid_homotopy C.D univ
  change C.d * H + H * C.d + C.rem = C.q at he
  have ha : C.d * H + H * C.d = C.discard := by
    rw [discard]; exact eq_sub_of_add_eq (G:=Grid p I) he
  refine ⟨C.discard * H * C.discard,?_,?_,?_,?_,?_,?_⟩
  · apply (eq_sub_iff_add_eq (G:=Grid p I)).mp
    change _ = C.discard
    rw [← mul_assoc,← mul_assoc,C.ed.eq,mul_assoc C.discard C.d,mul_assoc _ C.discard C.d,
      ← C.ed.eq,← mul_assoc (C.discard * H) C.d,mul_assoc C.discard H C.d,← add_mul,← mul_add,ha,
      discard_sq,discard_sq]
  · rw [← mul_assoc,← mul_assoc,discard,mul_sub C.q C.q C.rem,C.q_sq,C.q_rem]
  · rw [mul_assoc,discard,sub_mul C.q C.rem C.q,C.q_sq,C.rem_q]
  · rw [mul_apply_eq_comp,discard,LinearMap.sub_apply,C.seed_clip,C.fixed,sub_self,map_zero]
  · rw [← mul_assoc,← mul_assoc,discard,mul_sub C.rem C.q C.rem,C.rem_q,C.rem_sq,sub_self (G:=Grid p I),zero_mul,zero_mul]
  · intro t u k ht h
    have ht' : 0 ≤ t := zero_le_one.trans ht
    have he' := C.discard_cost (k:=k) ht h
    have hy := hH (C.wt k ht) t _ (by positivity) (C.good_piece ht h)
    simpa only [one_mul,mul_one] using (he'.mul hy).mul he'

end Chart

end TgfqtLongProof.Polar.Box
end
