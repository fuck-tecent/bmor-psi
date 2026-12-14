import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior008
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior009
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior010
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior011
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior006
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior012
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior001
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior002
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior005
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior013

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.ABC.Split.Displacement
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Split

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} {K σ : Type*} [CommRing K]

def P (p s : ℕ) : ℝ := (p : ℝ) ^ (s-1)

theorem P_nonneg : 0 ≤ P p s := pow_nonneg (Nat.cast_nonneg _) _

theorem P_pos [Fact p.Prime] : 0 < P p s :=
  pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _

def basePow (p s : ℕ) [NeZero s] (i : σ) : WP σ s K :=
  X (i, 0) ^ (p ^ (s-1))

def displacement (p s : ℕ) [NeZero s] (k : σ →₀ ℕ) : Mixed σ s K :=
  disp (basePow p s) k

theorem homog_basePow [NeZero s] (i : σ) :
    Homog (wt p) (P p s) (basePow p s i : WP σ s K) := by
  simpa only [Nat.cast_pow, mul_one, P, basePow] using
    (Homog.X (w := wt p) (R := K) (i := (i, (0 : Fin s))) (d := 1) (by simp [wt])).pow
      (p ^ (s-1))

theorem degree_displacement [NeZero s] (k : σ →₀ ℕ) :
    WittDeg p (P p s * k.degree) (displacement p s k : Mixed σ s K) :=
  disp_induction _ _ (WittDeg p) WittDeg.one
    (fun i => (WittDeg.C (homog_basePow i).deg).sub ((WittDeg.X i).mono P_nonneg))
    WittDeg.mul k

variable [Fact p.Prime]

def JointLow (z : σ → W p s K) (r : ℝ) (f : Mixed σ s K) : Prop :=
  ∀ m : σ →₀ ℕ, Low (wt p) (r - P p s * m.degree) (shift z (f.coeff m))

variable {z : σ → W p s K} {r r' : ℝ} {f g : Mixed σ s K}

theorem JointLow.sub (hf : JointLow z r f) (hg : JointLow z r g) :
    JointLow z r (f - g) := by
  intro m; rw [coeff_sub_apply, map_sub]; exact (hf m).sub (hg m)

theorem JointLow.mul (hf : JointLow z r f) (hg : JointLow z r' g) :
    JointLow z (r + r') (f * g) := by
  classical
  intro m
  rw [coeff_mul_apply, map_sum]
  apply Low.sum
  rintro ⟨k, l⟩ hkl
  obtain rfl : k + l = m := Finset.mem_antidiagonal.mp hkl
  rw [map_mul, map_add, Nat.cast_add, mul_add, add_sub_add_comm]
  exact (hf k).mul (hg l)

theorem JointLow.C {a : WP σ s K} (ha : Low (wt p) r (shift z a)) :
    JointLow z r (C a) := by
  classical
  intro m
  rw [coeff_C_apply]
  split
  · subst m; simpa using ha
  · rw [map_zero]; exact Low.zero

theorem JointLow.one : JointLow z 0 1 := by
  refine JointLow.C (a := 1) ?_
  rw [map_one]; exact Low.one le_rfl

theorem JointLow.X (i : σ) : JointLow z (P p s) (X i) := by
  classical
  intro m
  rw [coeff_X_apply]
  split
  · subst m
    rw [map_one]
    exact Low.one (by simp)
  · rw [map_zero]; exact Low.zero

theorem JointLow.rect (hf : JointLow z r f) {d : ℝ} {J : ℕ}
    (h : d + P p s * J < r) : Rect z d J f 0 := by
  intro m hm
  rw [coeff_zero_apply, Jet, sub_zero]
  exact (hf m).high (lt_sub_iff_add_lt.mpr <| lt_of_le_of_lt
    (by gcongr; exact P_nonneg) h)

variable [NeZero s]

def center (z : σ → W p s K) (i : σ) : K :=
  W.base (z i) ^ (p ^ (s-1))

variable [CharP K p]

theorem shift_basePow (z : σ → W p s K) (i : σ) :
    shift z (basePow p s i) = C (center z i) + basePow p s i := by
  unfold center basePow
  rw [map_pow, shift_X, ← W.base_apply, map_add, W.base_map, base_wx, add_pow_char_pow,
    map_pow]

theorem jointLow_atom (z : σ → W p s K) (i : σ) :
    JointLow z (P p s) (ordShift (center z) (C (basePow p s i) - X i)) := by
  rw [map_sub, ordShift_C, ordShift_X, ← sub_sub, ← map_sub]
  refine (JointLow.C ?_).sub (.X i)
  rw [map_sub, shift_basePow, shift_C, add_sub_cancel_left]
  exact (homog_basePow i).low

theorem jointLow_displacement (z : σ → W p s K) (k : σ →₀ ℕ) :
    JointLow z (P p s * k.degree) (ordShift (center z) (displacement p s k)) := by
  refine disp_induction _ _ (fun r f => JointLow z r (ordShift (center z) f))
    ?_ (jointLow_atom z) ?_ k
  · rw [map_one]
    exact JointLow.one
  · intro _ _ _ _ hf hg
    rw [map_mul]; exact hf.mul hg

theorem rect_displacement (z : σ → W p s K)
    {d : ℝ} {J : ℕ} (hd : d < P p s * (J + 1))
    {k : σ →₀ ℕ} (hk : 2 * J < k.degree) :
    Rect z d J (ordShift (center z) (displacement p s k)) 0 := by
  apply (jointLow_displacement z k).rect
  have kn : J + 1 + J ≤ k.degree := by omega
  calc
    _ < P p s * (J + 1) + P p s * J := by gcongr
    _ ≤ P p s * k.degree := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast kn) P_nonneg

end OAI.NumberTheory.ABC.Split
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Split.Factor
section
section

open MvPolynomial

namespace OAI.NumberTheory.ABC.Split

theorem factor_base {σ τ R : Type*} [Fintype σ] [Fintype τ] [Zero τ]
    [CommSemiring R] {P : ℕ} (hP : 0 < P)
    (w e : σ × τ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hbase : ∀ i, w (i, 0) = 1)
    (he : ∀ i, e (i, 0) = 0) (hed : ∀ i j, j ≠ 0 → w (i, j) ≤ e (i, j))
    (m : σ × τ →₀ ℕ) (a : R) :
    ∃ (d : σ →₀ ℕ) (r : σ × τ →₀ ℕ),
      Finsupp.weight w r ≤ Finsupp.weight e m + Fintype.card σ * (P : ℝ) ∧
      (P : ℝ) * d.degree ≤ Finsupp.weight w m ∧
      monomial m a = monomial r a *
        aeval (fun i => X (i, 0) ^ P) (monomial d (1 : R)) := by
  classical
  let d := Finsupp.equivFunOnFinite.symm fun i => m (i, 0) / P
  let r := Finsupp.equivFunOnFinite.symm fun x => if x.2 = 0 then m x % P else m x
  have tail (i : σ) (j : τ) (hj : j ∈ Finset.univ.erase 0) : r (i, j) = m (i, j) :=
    ite_eq_right (Finset.mem_erase.mp hj).1
  refine ⟨d, r, ?_, ?_, ?_⟩
  · rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type, Fintype.sum_prod_type,
      ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : τ)),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : τ)), he, smul_zero, add_zero, hbase]
    refine add_le_add (Finset.sum_le_sum fun j hj => ?_) ?_
    · rw [tail _ _ hj]
      exact nsmul_le_nsmul_right (hed _ _ (Finset.mem_erase.mp hj).1) _
    · simpa [r] using (Nat.mod_lt (m (i, 0)) hP).le
  · rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_prod_type, Finsupp.degree_eq_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => le_trans ?_
      (Finset.single_le_sum (fun j _ => smul_nonneg (Nat.zero_le _) (hw (i, j)))
        (Finset.mem_univ 0))
    rw [hbase, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.mul_div_le (m (i, 0)) P
  · rw [aeval_monomial, map_one, one_mul, monomial_eq, monomial_eq, mul_assoc]
    congr 1
    rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
      Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type, Fintype.prod_prod_type,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : τ)),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : τ)), mul_assoc]
    congr 1
    · exact Finset.prod_congr rfl fun j hj => by rw [tail i j hj]
    · rw [← pow_mul, ← pow_add]
      simp [r, d, Nat.mod_add_div]

end OAI.NumberTheory.ABC.Split
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Split.Encode
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Split

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K : Type*} [Field K] {s : ℕ} [NeZero s]

def Encoded (p : ℕ) [Fact p.Prime] (d : ℝ) (J : ℕ)
    (h : MvPolynomial σ K) (wd : ℝ) (td : ℕ) (Φ : Mixed σ s K) : Prop :=
  ∃ B : Mixed σ s K, WittDeg p wd B ∧ B.totalDegree ≤ td ∧
    ∀ z : σ → W p s K, Rect z d J
      (ordShift (center z) (ordinary h * B)) (ordShift (center z) Φ)

variable {p : ℕ} [Fact p.Prime] {h : MvPolynomial σ K} {d wd : ℝ} {J td : ℕ}
  {Φ Φ' : Mixed σ s K}

theorem Encoded.of_rect_zero
    (hΦ : ∀ z : σ → W p s K, Rect z d J (ordShift (center z) Φ) 0) :
    Encoded p d J h wd td Φ :=
  ⟨0, .zero, by simp, fun z => by rw [mul_zero, map_zero]; exact (hΦ z).symm⟩

theorem Encoded.zero : Encoded p d J h wd td (0 : Mixed σ s K) :=
  Encoded.of_rect_zero fun _ => by rw [map_zero]; exact .refl _

theorem Encoded.add (hΦ : Encoded p d J h wd td Φ)
    (hΦ' : Encoded p d J h wd td Φ') :
    Encoded p d J h wd td (Φ + Φ') := by
  obtain ⟨B, hw, ht, hz⟩ := hΦ
  obtain ⟨B', hw', ht', hz'⟩ := hΦ'
  refine ⟨B + B', hw.add hw', (totalDegree_add ..).trans (max_le ht ht'), fun z => ?_⟩
  rw [mul_add, map_add, map_add]
  exact (hz z).add (hz' z)

theorem Encoded.sum {ι : Type*} {t : Finset ι} {a : ι → Mixed σ s K}
    (ha : ∀ i ∈ t, Encoded p d J h wd td (a i)) :
    Encoded p d J h wd td (∑ i ∈ t, a i) :=
  Finset.sum_induction _ _ (fun _ _ => Encoded.add) Encoded.zero ha

variable [CharP K p]

theorem encoded_term {m : WP σ s K} {w : ℝ} {r : MvPolynomial σ K}
    (hd : d < P p s * (J + 1))
    (hm : Deg (wt p) w m)
    (hw : w + P p s * (2 * J) ≤ wd)
    (hr : r.totalDegree ≤ td)
    (hdiv : ∀ k : σ →₀ ℕ, k.degree ≤ 2 * J → h ∣ hasse k (h * r)) :
    Encoded p d J h wd td (C (m * aeval (basePow p s) (h * r))) := by
  rw [map_mul, taylor, Finset.mul_sum]
  refine Encoded.sum fun k hk => ?_
  rw [← mul_assoc]
  rcases le_or_gt k.degree (2 * J) with hk' | hk'
  · obtain ⟨q, hq⟩ := hdiv k hk'
    rw [hq, map_mul, mul_left_comm, mul_assoc]
    refine ⟨_, ?_, ?_, fun _ => .refl _⟩
    · refine (((WittDeg.C hm).mul (.ordinary q)).mul (degree_displacement k)).mono ?_
      rw [add_zero]
      refine le_trans ?_ hw
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hk') P_nonneg)
    · refine (totalDegree_mul ..).trans ?_
      refine le_trans (add_le_add ?_ (totalDegree_disp _ k))
        ((totalDegree_hasse_quot hk hq).trans hr)
      exact (totalDegree_mul ..).trans (by simpa using totalDegree_ordinary (s := s) q)
  · refine Encoded.of_rect_zero fun z => ?_
    rw [map_mul]
    refine ((rect_displacement z hd hk').mul_left _).trans ?_
    rw [mul_zero]; exact .refl _

theorem encoded_residual [Fintype σ]
    {M E : ℝ} {a : MvPolynomial σ K} {R : WP σ s K}
    (hd : d < P p s * (J + 1))
    (hM : Deg (wt p) (M * P p s) R)
    (hE : Deg (energy p) E R)
    (ht : a.totalDegree + M ≤ (td : ℝ))
    (hw : E + Fintype.card σ * P p s + P p s * (2 * J) ≤ wd)
    (hdiv : ∀ (q : MvPolynomial σ K) (k : σ →₀ ℕ), k.degree ≤ 2 * J →
      h ∣ hasse k (h * a * q)) :
    Encoded p d J h wd td (C (aeval (basePow p s) (h * a) * R)) := by
  rw [R.as_sum, Finset.mul_sum, map_sum]
  refine Encoded.sum fun m hm => ?_
  have wn (i : σ × Fin s) : 0 ≤ wt p i := pow_nonneg (Nat.cast_nonneg _) _
  have we (i : σ) (j : Fin s) (hj : j ≠ 0) :
      wt p (i,j) ≤ energy p (i,j) := by
    have hj' : 1 ≤ j.val := Nat.pos_of_ne_zero fun h' => hj (Fin.ext h')
    exact le_mul_of_one_le_left (wn _) (by exact_mod_cast hj')
  obtain ⟨k, r, hr, hk, heq⟩ := factor_base (P := p ^ (s-1))
    (pow_pos (Fact.out : p.Prime).pos _) (wt p) (energy p) wn
    (by simp [wt]) (by simp [energy]) we m (R.coeff m)
  rw [heq]
  change Encoded _ _ _ _ _ _ (C (_ * (_ * aeval (basePow p s) _)))
  rw [mul_left_comm, ← map_mul, mul_assoc h]
  rw [Nat.cast_pow] at hr hk
  refine encoded_term hd (Deg.monomial ?_) hw ?_ ?_
  · exact hr.trans (add_le_add (hE m hm) le_rfl)
  · have hk' : (k.degree : ℝ) ≤ M := by
      refine (mul_le_mul_iff_left₀ (P_pos (p := p) (s := s))).mp ?_
      rw [mul_comm]
      exact hk.trans (hM m hm)
    have ht' : (a.totalDegree : ℝ) + k.degree ≤ td := (add_le_add le_rfl hk').trans ht
    exact (totalDegree_mul ..).trans
      ((add_le_add le_rfl (totalDegree_monomial_le ..)).trans (by exact_mod_cast ht'))
  · simpa only [← mul_assoc] using hdiv (monomial k 1)

end OAI.NumberTheory.ABC.Split
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Split.Pairing
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Split

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.PolyAction

section

variable {σ τ A : Type*} [Finite σ] [Fintype τ] [CommSemiring A]

theorem pairing_coeff {L : τ → ℕ} (z : σ → A) (R B : τ → MvPolynomial σ A)
    (hB : ∀ t, (B t).totalDegree ≤ L t)
    (J : σ →₀ ℕ)
    (S : (Σ t, Mon σ (L t)) → A)
    (hS : ∀ t I, S ⟨t, I⟩ = (R t * translate z (monomial I.val 1)).coeff J) :
    ∑ r : Σ t, Mon σ (L t), (B r.1).coeff r.2.val * S r =
      (∑ t, R t * translate z (B t)).coeff J := by
  rw [Fintype.sum_sigma, coeff_sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_rhs => rw [← fromCoeffs_coeffVec (hB t), fromCoeffs_apply, map_sum,
    Finset.mul_sum, coeff_sum_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hS, ← coeff_C_mul_apply, mul_left_comm, ← translate_C z, ← map_mul,
    C_mul_monomial, mul_one]
  rfl

end

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
variable {J : ℕ} {d : ℝ}

def Normalizes (z : σ → W p s K) (d : ℝ) (J : ℕ) (x : σ → K) (Ω : Mixed σ s K) : Prop :=
  ∀ m : Mon σ J, ∃ V : Mixed σ s K,
    WittDeg p d V ∧ V.totalDegree ≤ J ∧
    Rect z d J (Ω * ordShift x V) (monomial m.val 1)

theorem normalizes_witt {z : σ → W p s K} {Φ A : WP σ s K}
    (hdeg : Deg (wt p) d A) (hinv : Jet z d (Φ * A) 1) (x : σ → K) :
    Normalizes z d J x (C Φ) := by
  intro m
  refine ⟨C A * ordinary (translate (-x) (monomial m.val 1)), ?_, ?_, ?_⟩
  · exact ((WittDeg.C hdeg).mul (.ordinary _)).mono (add_zero d).le
  · refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_ordinary _).trans ((totalDegree_translate_le ..).trans
      ((totalDegree_monomial_le ..).trans m.le))
  · rw [map_mul, ordShift_C, ← mul_assoc, ← map_mul, ← ordinary_translate,
      translate_translate, add_neg_cancel, translate_zero, AlgHom.id_apply,
      ordinary_monomial, map_one]
    refine ((Rect.C hinv).mul_right _).trans ?_
    rw [map_one, one_mul]; exact .refl _

variable {ι Alt τ : Type*} [Finite σ] [DecidableEq σ] [Fintype τ]

theorem hasCert_pairing
    {L : τ → ℕ} {z : ι → σ → W p s K} {D bound : ℝ}
    {probe : ι → Alt → Matrix (Σ t, Mon σ (L t)) (Mon σ J) K}
    {first : Alt} {target : ι}
    (x : ι → σ → K)
    (R : ι → Alt → τ → Mixed σ s K)
    (B : τ → Mixed σ s K)
    (Ω : ι → Mixed σ s K)
    (hprobe : ∀ i ℓ t I m, C (probe i ℓ ⟨t, I⟩ m) =
      (R i ℓ t * ordShift (x i) (monomial I.val 1)).coeff m.val)
    (hW : ∀ t, WittDeg p D (B t))
    (hL : ∀ t, (B t).totalDegree + J ≤ L t)
    (hΩ : ∀ i ℓ, Rect (z i) d J (∑ t, R i ℓ t * ordShift (x i) (B t)) (Ω i))
    (hn : Normalizes (z target) d J (x target) (Ω target))
    (hbound : D + d ≤ bound) :
    HasCert z probe first target bound d := by
  choose V hw hl hv using hn
  let G : Matrix (Mon σ J) (Σ t, Mon σ (L t)) (WP σ s K) :=
    .of fun m r => (B r.1 * V m).coeff r.2.val
  have product (i : ι) (ℓ : Alt) (m k : Mon σ J) :
      Jet (z i) d
        ((G * (probe i ℓ).map (C (σ := σ × Fin s))) m k)
        ((Ω i * ordShift (x i) (V m)).coeff k.val) := by
    have hb (t : τ) : (B t * V m).totalDegree ≤ L t :=
      (totalDegree_mul ..).trans ((Nat.add_le_add_left (hl m) _).trans (hL t))
    have he := pairing_coeff (C ∘ x i) (R i ℓ) (fun t => B t * V m) hb k.val
      (fun r => C (probe i ℓ r k)) (fun t I => hprobe i ℓ t I k)
    simp only [map_mul, ← mul_assoc, ← Finset.sum_mul] at he
    exact (Jet.of_eq he).trans ((hΩ i ℓ).mul_right _ k.val k.le)
  refine ⟨G, ?_, ?_, ?_⟩
  · exact fun m r => (((hW r.1).mul (hw m)) r.2.val).mono hbound
  · exact fun i ℓ m k => (product i first m k).trans (product i ℓ m k).symm
  · intro m k
    refine (product target first m k).trans ?_
    simpa only [Matrix.one_apply, coeff_monomial_apply, Mon.val_injective.eq_iff]
      using hv m k.val k.le

end OAI.NumberTheory.ABC.Split
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Witt.JetInverse
section
section

namespace OAI.NumberTheory.ABC.Witt

open MvPolynomial

variable {σ R : Type*} [CommRing R] {p s : ℕ} [Fact p.Prime]

theorem exists_jet_rep (z : σ → W p s R) (d : ℝ) (f : WP σ s R) :
    ∃ g, Deg (wt p) d g ∧ Jet z d g f := by
  let P := fun m : σ × Fin s →₀ ℕ => Finsupp.weight (wt p) m ≤ d
  refine ⟨shift (-z) (keep P (shift z f)), Deg.shift (onSupp_keep P _) _, ?_⟩
  classical
  refine Jet.iff_coeff.mpr fun m hm => ?_
  rw [shift_shift_neg, coeff_keep, ite_eq_left (show P m from hm)]

variable {z : σ → W p s R} {d : ℝ} {f : WP σ s R}

theorem jet_pow_zero (hf : waeval z f = 0) {n : ℕ} (hn : d < n) :
    Jet z d (f ^ n) 0 := by
  rw [Jet, sub_zero, map_pow]
  have hl : Low (wt p) 1 (shift z f) := by
    intro m hm
    have hm' : m.degree ≠ 0 := fun h => mem_support_iff.mp hm
      (by rw [m.degree_eq_zero_iff.mp h, ← constantCoeff_eq, constantCoeff_shift, hf])
    refine le_trans ?_ (weight_mono (w := 1) (one_le_wt p) m)
    rw [weight_one, Nat.one_le_cast]
    exact Nat.pos_of_ne_zero hm'
  exact (hl.pow n).high (by simpa using hn)

theorem exists_jet_inverse (hf : IsUnit (waeval z f)) (d : ℝ) :
    ∃ g, Deg (wt p) d g ∧ Jet z d (f * g) 1 := by
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp hf
  obtain ⟨n, hn⟩ := exists_nat_gt d
  let r := 1 - f * C a
  have hr : waeval z r = 0 := by simp [r, ha]
  obtain ⟨g, hdeg, hg⟩ := exists_jet_rep z d
    (C a * ∑ i ∈ Finset.range n, r ^ i)
  refine ⟨g, hdeg, (hg.mul_left f).trans ?_⟩
  rw [← mul_assoc, show f * C a = 1 - r by rw [sub_sub_cancel], mul_neg_geom_sum]
  simpa only [sub_zero] using (Jet.refl 1).sub (jet_pow_zero hr hn)

end OAI.NumberTheory.ABC.Witt
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Rational.Split
section
namespace OAI.NumberTheory.ABC.Rational

open OAI.NumberTheory.ABC.Witt MvPolynomial Split

variable {σ : Type} {p s : ℕ} [Fact p.Prime] [NeZero s]

private theorem encoded_prod [Fintype σ] {K τ : Type} [Field K] [CharP K p] [Fintype τ]
    {g : τ → MvPolynomial σ K} {b n : τ → ℕ} {R : WP σ s K}
    {J : ℕ} {d M E wd : ℝ}
    (hg : ∀ e, (g e).totalDegree ≤ n e)
    (hd : d < P p s * (J + 1))
    (hM : Deg (wt p) ((M - ∑ e, (b e : ℝ) * n e) * P p s) R)
    (hE : Deg (energy p) E R)
    (hw : E + Fintype.card σ * P p s + P p s * (2 * J) ≤ wd) :
    let b' (e : τ) := b e - 2 * J
    let H : ℕ := ∑ e, b' e * n e
    Encoded p d J (∏ e, g e ^ b' e) wd ⌈M - H⌉₊
      (C ((∏ e, aeval (basePow p s) (g e) ^ b e) * R)) := by
  intro b' H
  let h := ∏ e, g e ^ b' e
  let a := ∏ e, g e ^ (b e - b' e)
  have hb (e : τ) : b' e ≤ b e := Nat.sub_le ..
  have ha : h * a = ∏ e, g e ^ b e := by
    unfold h a
    simp only [← Finset.prod_mul_distrib, ← pow_add, Nat.add_sub_cancel' (hb _)]
  have ht : H + a.totalDegree ≤ ∑ e, b e * n e := by
    refine le_trans (add_le_add le_rfl (totalDegree_finsetProd ..)) ?_
    unfold H
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    refine le_trans (add_le_add le_rfl
      ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hg e)))) ?_
    rw [← add_mul, Nat.add_sub_cancel' (hb e)]
  simp only [← map_pow, ← map_prod, ← ha]
  refine encoded_residual hd hM hE ?_ hw ?_
  · have ht' : (H : ℝ) + a.totalDegree ≤ ∑ e, (b e : ℝ) * n e := by exact_mod_cast ht
    refine le_trans ?_ (Nat.le_ceil _)
    linarith only [ht']
  · intro q k hk
    rw [ha]
    exact Residual.dvd_hasse_prod_pow_mul _ _ _ _ _ hk

private theorem evalU_eq (q : MvPolynomial σ ℤ) :
    evalU p s q =
      aeval (basePow p s) (map (Int.castRingHom (ZMod p)) q) := by
  rw [aeval_eq_eval₂Hom, eval₂Hom_map_hom,
    show (algebraMap _ _).comp _ = Int.castRingHom _ from Subsingleton.elim ..]
  rfl

variable {ι : Type} {E T : ℕ} {F : Form σ E} {ε ρ : ℝ}
  {z : ι → σ → ℤ} {iStar : ι}

private theorem factors [Fintype σ]
    (res : HasResidual p s F ε ρ T z iStar)
    (hρ : ρ ≤ 1) (hf : Fintype.card σ ≤ T) :
    let J := ⌊ρ * T⌋₊
    let D := T * P p s
    let zw (i : ι) (j : σ) : W p s (ZMod p) := z i j
    ∃ Φ : WP σ s (ZMod p), waeval (zw iStar) Φ ≠ 0 ∧
      ∀ ℓ, ∃ B : Mixed σ s (ZMod p),
        WittDeg p ((s + 2) * D) B ∧
        B.totalDegree + J ≤ F.L ε T J ℓ ∧
        ∀ i, Rect (zw i) (ρ * D) J
          (ordShift (center (zw i))
            (ordinary (map (Int.castRingHom _) (F.h ε T J ℓ)) * B))
          (C Φ) := by
  intro J D zw
  have hp : 0 < P p s := P_pos
  have hd : ρ * D < P p s * (J + 1) := by
    unfold D
    rw [← mul_assoc, mul_comm (P p s)]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hp
  have hJ : J ≤ T := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)
  have hw : ((s : ℝ) - 1) * D + Fintype.card σ * P p s + P p s * (2 * J) ≤
      (s + 2) * D := by
    calc
      _ ≤ ((s : ℝ) - 1) * D + T * P p s + P p s * (2 * T) := by gcongr
      _ = _ := by unfold D; ring
  obtain ⟨Φ, hΦ, hall⟩ := res
  refine ⟨Φ, hΦ, fun ℓ => ?_⟩
  obtain ⟨R, hM, hE, hz⟩ := hall ℓ
  simp only [evalU_eq] at hz
  have hg (e : Fin E) :
      (map (Int.castRingHom (ZMod p)) (F.g ℓ e)).totalDegree ≤ F.n ℓ e :=
    le_trans (Finset.sup_mono (support_map_subset ..)) (F.deg ℓ e)
  obtain ⟨B, hW, ht, hrect⟩ := encoded_prod hg hd hM hE hw
  refine ⟨B, hW, Nat.add_le_add ht hJ, fun i => ?_⟩
  conv => enter [4, 2, 1, 2]; simp only [Form.h, map_prod, map_pow]
  refine (hrect (zw i)).trans ?_
  rw [ordShift_C]
  exact Rect.C (hz i).symm

private theorem pair_cast (u : σ → ℤ) (h : MvPolynomial σ ℤ)
    (I m : σ →₀ ℕ) :
    let zw (j : σ) : W p s (ZMod p) := u j
    let x := center zw
    let h' := map (Int.castRingHom (ZMod p)) h
    C (σ := σ × Fin s)
        (Int.castRingHom (ZMod p) ((translate u (h * monomial I 1)).coeff m)) =
      (ordShift x (ordinary h') * ordShift x (monomial I 1)).coeff m := by
  intro zw x h'
  have hx : Int.castRingHom (ZMod p) ∘ u = x := by
    funext j
    simp only [Function.comp_apply, Int.coe_castRingHom, x, center, zw, map_intCast,
      ZMod.pow_card_pow]
  rw [← coeff_map, ← coeff_ordinary, map_translate, hx, ordinary_translate]
  rw [map_mul (map (Int.castRingHom (ZMod p))), map_monomial, map_one,
    map_mul ordinary, ordinary_monomial, map_one, map_mul]

private theorem degree_slack {n D ρ : ℝ} (hn : 3 ≤ n) (hρ : ρ ≤ 1) (hD : 0 ≤ D) :
    (n + 2) * D + ρ * D ≤ n^2 * D := by
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hD

theorem splitLemma : SplitLemma := by
  intro p s hp hne σ ι hσ hdec E F ε ρ T z iStar res hs _ hρ hf J D
  obtain ⟨Φ, hΦ, hall⟩ := factors res hρ hf
  choose B hw ht hrect using hall
  obtain ⟨A, ha, hinv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr hΦ) (ρ * D)
  let x (i : ι) := center fun j => (z i j : W p s (ZMod p))
  let H (ℓ : Fin 3) : Mixed σ s (ZMod p) :=
    ordinary (map (Int.castRingHom _) (F.h ε T J ℓ))
  refine hasCert_pairing x
    (fun i ℓ t => if t = ℓ then ordShift (x i) (H ℓ) else 0)
    B (fun _ => C Φ) ?_ hw ht ?_ (normalizes_witt ha hinv _) ?_
  · intro i ℓ t I m
    rw [Matrix.map_apply, Form.S_apply]
    by_cases h : t = ℓ
    · rw [ite_eq_left h, ite_eq_left h]
      exact pair_cast (z i) (F.h ε T J ℓ) I.val m.val
    · rw [ite_eq_right h, ite_eq_right h, zero_mul, coeff_zero_apply, Int.cast_zero, map_zero]
  · intro i ℓ
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← map_mul]
    exact hrect ℓ i
  · exact degree_slack (by exact_mod_cast hs) hρ
      (mul_nonneg (Nat.cast_nonneg _) P_nonneg)

end OAI.NumberTheory.ABC.Rational
end

-- OpenAI math · OAI.NumberTheory.ABC.Rational.Reduction
section
namespace OAI.NumberTheory.ABC.Rational

theorem forbidden (h : FiniteObstruction) : Forbidden :=
  assemble (integerObstruction_of_finiteObstruction h)
    (Vanishing.target_of_aux_bad Count.auxBound Zero.badBound) probeLemma
    (residual_of_stability Vanishing.stability) splitLemma

theorem reduction (h : FiniteObstruction) : Conjecture :=
  of_forbidden (forbidden h)

end OAI.NumberTheory.ABC.Rational
end

-- OpenAI math · OAI.NumberTheory.Transcendence.MatrixApprox.Defs
section
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

variable {m n K : Type*}

def MatSmall [Norm K] (h : ℝ) (A : Matrix m n K) : Prop :=
  ∀ i j, ‖A i j‖ ≤ Real.exp h

def LowRank [Fintype n] [Field K] (r : ℝ) (A : Matrix m n K) : Prop :=
  (A.rank : ℝ) ≤ r

def Near [Fintype n] [NormedField K] (r h : ℝ) (A B : Matrix m n K) : Prop :=
  ∃ X, LowRank r X ∧ MatSmall h (A - B - X)

structure Coord (m n K : Type*) [Fintype m] [Fintype n] [Semiring K] where
  mat : Matrix m n K
  inv : Matrix n m K
  mat_inv [DecidableEq m] : mat * inv = 1
  inv_mat [DecidableEq n] : inv * mat = 1

namespace Coord
variable {p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Semiring K]



def symm (G : Coord m n K) : Coord n m K where
  mat := G.inv
  inv := G.mat
  mat_inv := G.inv_mat
  inv_mat := G.mat_inv

def comp (G : Coord m n K) (H : Coord n p K) : Coord m p K where
  mat := G.mat * H.mat
  inv := H.inv * G.inv
  mat_inv := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc H.mat, mat_inv, Matrix.one_mul, mat_inv]
  inv_mat := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.inv, inv_mat, Matrix.one_mul, inv_mat]

def change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) : Matrix m p K :=
  G.mat * A * H.inv

def Small [Norm K] (G : Coord m n K) (h : ℝ) : Prop :=
  MatSmall h G.mat ∧ MatSmall h G.inv

end Coord

variable {ι : Type*} [Fintype ι] {μ ν : ι → Type*} [CommMonoid K]

def piKronecker (A : ∀ i, Matrix (μ i) (ν i) K) : Matrix (∀ i, μ i) (∀ i, ν i) K :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

theorem piKronecker_apply (A : ∀ i, Matrix (μ i) (ν i) K)
    (x : ∀ i, μ i) (y : ∀ i, ν i) :
    piKronecker A x y = ∏ i, A i (x i) (y i) := rfl

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Decoder.Decode
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

variable {k : Type*} [CommRing k]
  {n : ℕ} {L A R D B V M : Type*}
  [Fintype R] [DecidableEq D] [Fintype V]

def HasDecode (β : ℝ) (S : L → A → Matrix R D k) (first : A)
    (proj : Matrix B V k) (F : L → Fin n → M → Matrix V B k) : Prop :=
  ∀ (target : L) (mask : Fin n → M),
    ∃ dec : Matrix ((Fin n → B) × D) ((Fin n → V) × R) k,
      ∀ (i : L) (P : Fin n → Matrix V B k) (J : Finset (Fin n)),
        (J.card : ℝ) ≤ β * n →
        (∀ j ∉ J, P j = F i j (mask j)) →
        (∀ a, dec * (piKronecker P ⊗ₖ (S i first - S i a)) = 0) ∧
        (i = target → dec * (piKronecker P ⊗ₖ S i first)
          = piKronecker (fun j => proj * P j) ⊗ₖ (1 : Matrix D D k))

end OAI.NumberTheory.ABC.Decoder
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Transport.Core
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport

variable {ι κ τ G V B K : Type}

def discrepancy [Ring K] (x y : ι → Matrix V B K) (R : Matrix ι ι K) :
    Matrix (ι × V) (ι × B) K :=
  Matrix.of fun (i, v) (j, b) => R i j * (x j v b - y i v b)

def red (p : ℕ) (R : Matrix ι κ ℤ) : Matrix ι κ (ZMod p) :=
  R.map (Int.castRingHom (ZMod p))

def RowCost [Fintype κ] (R : Matrix ι κ ℤ) (h : ℝ) : Prop :=
  ∀ i, ∑ j, |(R i j : ℝ)| ≤ Real.exp h

def Match [Fintype ι] (x y : ι → G) (ℓ : ℝ) : Prop :=
  ∃ e : Equiv.Perm ι, (Nat.card {i // x i ≠ y (e i)} : ℝ) ≤ ℓ * Fintype.card ι

def EvenFibers (f : κ → ι) : Prop :=
  ∀ a b, Nat.card {j // f j = a} = Nat.card {j // f j = b}

end OAI.NumberTheory.ABC.Transport
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Cost.TailSplit
section
section

noncomputable section
namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)

variable {I X Y F : Type} {n : ℕ}

def vcat (A : I → Matrix Y X F) : Matrix (I × Y) X F :=
  Matrix.of fun p x => A p.1 p.2 x

def HasSplit [Field F] [Fintype X]
    (lam κ B : ℝ) (Δ : I → Fin n → Matrix Y X F) : Prop :=
  ∀ j, ∃ E E' : I → Matrix Y X F,
    (∀ i, Δ i j = E i + E' i) ∧
    LowRank (Real.exp (-lam * B) * Fintype.card X) (vcat E) ∧
    ∀ i, LowRank (Real.exp (-κ * B) * Fintype.card X) (E' i)

end OAI.NumberTheory.ABC.Cost
end
end
end
