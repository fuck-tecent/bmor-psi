import Conjectures.Erdos.P886.Part050

-- Arithmetic work from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Adapted to 4.36.0, using parts of the port at goldbach-proofs 4c30c74f242f249bc362662202547678ec81e5d3.
-- Short intervals application by Peilin Liu with OpenAI Codex.
-- Apache License, Version 2.0. Full sources and credits appear in P886.

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Construction
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open AlgebraicTransport HorizontalPacket NumberField Filter Real OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
private theorem descend {d s : ℕ} [NeZero s] [NeZero d] {P : Families d s}
    {K : Type} [Field K] {y : 𝓞 K}
    {R : Type} [CommRing R] [Algebra (𝓞 K) R]
    (u : 𝓞 K) (hu : u ≠ 0) [IsLocalization.Away u R]
    {T h ℓ : ℝ} {D : ℕ}
    (ride : Shuttle K P (box R d T)
      (fun x ↦ central d (algebraMap (𝓞 K) R y) * box R d T x) h ℓ D) :
    Shuttle K P (box (𝓞 K) d T)
      (fun x ↦ central d y * box (𝓞 K) d T x) h ℓ D := by
  refine Shuttle.delocalize (R := R) u hu ?_
  have cast (x) : Unitriangular.map (algebraMap (𝓞 K) R) (box (𝓞 K) d T x) = box R d T x := by
    unfold box
    rw [← Unitriangular.map_comp, Subsingleton.elim ((algebraMap (𝓞 K) R).comp _) (Int.castRingHom R)]
  simpa only [Function.comp_def, map_mul, map_central, cast] using ride
private theorem combine {d s : ℕ} [NeZero s] [NeZero d] {P : Families d s}
    {K : Type} [Field K] {y : 𝓞 K}
    {L T h k δ H : ℝ} {D E : ℕ}
    (expand : Shuttle K P (box (𝓞 K) d L) (box (𝓞 K) d T) h δ D)
    (center : Shuttle K P (box (𝓞 K) d T)
      (fun x ↦ central d y * box (𝓞 K) d T x) (2 * k) (5 * δ) E)
    (cost : 2 * (h + k) ≤ H) (pos : 0 < δ) :
    Shuttle K P (box (𝓞 K) d L)
      (fun x ↦ box (𝓞 K) d L x * central d y) H (8 * δ) (D * E * D) := by
  simp_rw [← central_comm]
  exact ((expand.trans center).trans (expand.symm.leftTranslate (central d y))).mono
    (by linarith only [cost]) (by linarith only [pos])
theorem of_hermite (interpolate : Hermite.InterpolationBound) : ShiftBound := by
  intro s r _ hs hr
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨d, ⟨J⟩⟩ := jetIndex_exists s r
  refine ⟨d, J.le, J.shape, ?_⟩
  intro _ a B L ha ha' hdB haB hL
  have hd := hs.trans J.le
  have one : (1 : ℝ) ≤ d := by exact_mod_cast (NeZero.one_le (n := d))
  have hL' : (d : ℝ)^4 ≤ L := calc
    _ ≤ (d : ℝ)^8 := by gcongr; norm_num
    _ ≤ B^8 := by gcongr
    _ ≤ _ := hL
  obtain ⟨p⟩ := Parameters.exists_parameters hr (NeZero.pos d) ha L
  obtain ⟨M, hM, budget⟩ := p.budgets one (lt_of_lt_of_le (by positivity) hL')
  refine ⟨M, hM, ?_⟩
  intro K _ _ y j cost hj hc enc
  have hW : 1 ≤ j + cost := hc.trans (le_add_of_nonneg_left hj)
  obtain ⟨u, R, hu, loc, ⟨C⟩⟩ := exists_code hj enc
  obtain ⟨T, hT, ⟨t, grid⟩, range, bound⟩ := budget C.positive C.D_le C.budget hW
  obtain ⟨e, path⟩ := OAI.NumberTheory.ABC.Transport.Expansion.proved hd ha ha' hdB haB hL t grid
  refine ⟨e + 2 + e, ?_⟩
  filter_upwards [path, far interpolate J p C (by omega) ha ha' hL' hT hW range]
    with q expand center
  intro P str
  obtain ⟨D, hD, step⟩ := expand P.onInt str.onInt
  obtain ⟨E, hE, middle⟩ := center P str
  refine ⟨D * E * D, ?_, ?_⟩
  · rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hD hE) hD
  · have first : Shuttle K P (box (𝓞 K) d L) (box (𝓞 K) d T)
        (q * T * exp L) (slack d L) D := Shuttle.of_int K _ step
    exact combine first (descend u hu middle) (bound q) (slack_pos ..)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPower
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Polynomial Finset
section SplitPower
variable {I R S : Type*} [CommSemiring R] [CommSemiring S]
def splitPower (n j : ℕ) (a b : I → R) (i : Fin n → I) : R :=
  (∏ k, (C (a (i k)) + X * C (b (i k)))).coeff j
lemma coeff_prod_affine [DecidableEq I] (s : Finset I) (a b : I → R) (j : ℕ) :
    (∏ k ∈ s, (C (a k) + X * C (b k))).coeff j =
      ∑ t ∈ s.powersetCard j, (∏ k ∈ t, b k) * ∏ k ∈ s \ t, a k := by
  have h : s.powersetCard j = s.powerset.filter (fun t ↦ j = t.card) := by
    ext; simp [eq_comm]
  simp_rw [add_comm (C _) (X * _)]
  rw [Finset.prod_add, finsetSum_coeff, h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.prod_mul_distrib, prod_const, mul_assoc, ← map_prod C, ← map_prod C,
    ← map_mul C, mul_comm, coeff_C_mul_X_pow]
lemma splitPower_sum (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i =
      ∑ s ∈ univ.powersetCard j, (∏ k ∈ s, b (i k)) * ∏ k ∈ univ \ s, a (i k) :=
  coeff_prod_affine univ (a ∘ i) (b ∘ i) j
lemma splitPower_sum_ite (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i =
      ∑ s ∈ univ.powersetCard j, ∏ k, if k ∈ s then b (i k) else a (i k) := by
  have h (s : Finset (Fin n)) : univ \ s = univ.filter (· ∉ s) := by ext; simp
  simp [splitPower_sum, Finset.prod_ite, h]
lemma map_splitPower (φ : R →+* S) (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    φ (splitPower n j a b i) = splitPower n j (φ ∘ a) (φ ∘ b) i := by
  unfold splitPower
  rw [← coeff_map, Polynomial.map_prod]
  simp
lemma splitPower_perm (n j : ℕ) (a b : I → R) (i : Fin n → I) (e : Equiv.Perm (Fin n)) :
    splitPower n j a b (i ∘ e) = splitPower n j a b i := by
  unfold splitPower
  rw [← Equiv.prod_comp e (fun k ↦ C (a (i k)) + X * C (b (i k)))]
  rfl
lemma splitPower_zero (n : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n 0 a b i = ∏ k, a (i k) := by
  simp [splitPower_sum]
lemma splitPower_of_lt {n j : ℕ} (h : n < j) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i = 0 := by
  rw [splitPower_sum, Finset.powersetCard_eq_empty.mpr (by simpa using h), Finset.sum_empty]
lemma splitPower_smul_right (n j : ℕ) (a b : I → R) (z : R) (i : Fin n → I) :
    splitPower n j a (z • b) i = z ^ j * splitPower n j a b i := by
  rw [splitPower_sum, splitPower_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp [Finset.prod_mul_distrib, (mem_powersetCard.mp hs).2, mul_assoc]
lemma splitPower_smul_left (n j : ℕ) (a b : I → R) (z : R) (i : Fin n → I) :
    splitPower n j (z • a) b i = z ^ (n - j) * splitPower n j a b i := by
  rw [splitPower_sum, splitPower_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp [Finset.prod_mul_distrib, Finset.card_sdiff_of_subset, (mem_powersetCard.mp hs).2]
  exact mul_left_comm _ _ _
end SplitPower
section SplitDot
variable {I R S : Type*} [Finite I] [CommRing R] [CommRing S] {n : ℕ}
def splitDot (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) : R :=
  letI := Fintype.ofFinite (Fin n → I)
  ∑ i, (f i : R) * splitPower n j a b i
lemma splitDot_sum [inst : Fintype (Fin n → I)] (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    splitDot f j a b = ∑ i, (f i : R) * splitPower n j a b i := by
  rw [show inst = Fintype.ofFinite _ from Subsingleton.elim _ _]
  rfl
lemma map_splitDot (φ : R →+* S) (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    φ (splitDot f j a b) = splitDot f j (φ ∘ a) (φ ∘ b) := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, map_sum, map_mul, map_intCast, map_splitPower]
lemma splitDot_zero [Fintype (Fin n → I)] (f : (Fin n → I) → ℤ) (a b : I → R) :
    splitDot f 0 a b = ∑ i, (f i : R) * ∏ k, a (i k) := by
  simp [splitDot_sum, splitPower_zero]
lemma splitDot_of_lt (f : (Fin n → I) → ℤ) {j : ℕ} (h : n < j) (a b : I → R) :
    splitDot f j a b = 0 := by
  let := Fintype.ofFinite I
  simp [splitDot_sum, splitPower_of_lt h]
lemma splitDot_smul_left (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) (z : R) :
    splitDot f j (z • a) b = z ^ (n - j) * splitDot f j a b := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, splitPower_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
lemma splitDot_smul_right (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) (z : R) :
    splitDot f j a (z • b) = z ^ j * splitDot f j a b := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, splitPower_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
def PairVanishes (f : (Fin n → I) → ℤ) (θ : ℝ) (a b : I → R) : Prop :=
  ∀ j : ℕ, (j : ℝ) ≤ θ * n → splitDot f j a b = 0
namespace PairVanishes
variable {f : (Fin n → I) → ℤ} {θ : ℝ} {a b : I → R}
lemma mono (h : PairVanishes f θ a b) {θ' : ℝ} (h' : θ' ≤ θ) :
    PairVanishes f θ' a b :=
  fun j hj ↦ h j (hj.trans <| mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg _))
lemma of_le_degree (h : ∀ j : ℕ, (j : ℝ) ≤ θ * n → j ≤ n → splitDot f j a b = 0) :
    PairVanishes f θ a b := by
  intro j hj
  exact (le_or_gt j n).elim (h j hj) (fun h' ↦ splitDot_of_lt f h' a b)
lemma map (h : PairVanishes f θ a b) (φ : R →+* S) :
    PairVanishes f θ (φ ∘ a) (φ ∘ b) := by
  intro j hj
  rw [← map_splitDot, h j hj, map_zero]
lemma map_iff (φ : R →+* S) (hi : Function.Injective φ) :
    PairVanishes f θ (φ ∘ a) (φ ∘ b) ↔ PairVanishes f θ a b := by
  refine ⟨fun h j hj ↦ hi ?_, fun h ↦ h.map _⟩
  rw [map_splitDot, h j hj, map_zero]
lemma smul_left (h : PairVanishes f θ a b) (z : R) :
    PairVanishes f θ (z • a) b := by
  intro j hj
  rw [splitDot_smul_left, h j hj, mul_zero]
lemma smul_right (h : PairVanishes f θ a b) (z : R) :
    PairVanishes f θ a (z • b) := by
  intro j hj
  rw [splitDot_smul_right, h j hj, mul_zero]
end PairVanishes
end SplitDot
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerEval
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
variable {I : Type*} {n : ℕ}
namespace PairVanishes
variable [Finite I] {f : (Fin n → I) → ℤ} {θ : ℝ} {σ K : Type*} [Field K]
open MvPolynomial
lemma of_zcl (a b : I → MvPolynomial σ K) {S : Set (σ → K)}
    (h : ∀ y ∈ S, PairVanishes f θ (eval y ∘ a) (eval y ∘ b))
    {x : σ → K} (hx : x ∈ zcl S) :
    PairVanishes f θ (eval x ∘ a) (eval x ∘ b) := by
  intro j hj
  rw [← map_splitDot]
  apply hx
  intro y hy
  rw [map_splitDot]
  exact h y hy j hj
lemma of_zcl_left {a b : I → K} {S : Set (I → K)}
    (ha : a ∈ zcl S) (h : ∀ x ∈ S, PairVanishes f θ x b) :
    PairVanishes f θ a b := by
  simpa [Function.comp_def] using of_zcl (f := f) (θ := θ) X (C ∘ b)
    (by simpa [Function.comp_def] using h) ha
lemma of_zcl_right {a b : I → K} {S : Set (I → K)}
    (hb : b ∈ zcl S) (h : ∀ y ∈ S, PairVanishes f θ a y) :
    PairVanishes f θ a b := by
  simpa [Function.comp_def] using of_zcl (f := f) (θ := θ) (C ∘ a) X
    (by simpa [Function.comp_def] using h) hb
lemma of_grid {a b : I → MvPolynomial σ K} (s : σ → Set K) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → K, (∀ i, x i ∈ s i) → PairVanishes f θ (eval x ∘ a) (eval x ∘ b)) :
    PairVanishes f θ a b := by
  intro j hj
  apply funext_set s hs
  intro y hy
  rw [map_splitDot, map_zero]
  exact h y (fun i ↦ hy i (Set.mem_univ _)) j hj
lemma of_roots [CharZero K] [IsAlgClosed K] {a b : I → MvPolynomial σ K}
    (h : ∀ x : σ → K, (∀ i, IsOfFinOrder (x i)) → PairVanishes f θ (eval x ∘ a) (eval x ∘ b)) :
    PairVanishes f θ a b :=
  of_grid _ (fun _ ↦ infinite_roots K) h
lemma of_roots_map [CharZero K] [IsAlgClosed K] {R : Type*} [CommRing R]
    (φ : R →+* K) (hi : Function.Injective φ) {a b : I → MvPolynomial σ R}
    (h : ∀ x : σ → K, (∀ i, IsOfFinOrder (x i)) →
      PairVanishes f θ (eval₂Hom φ x ∘ a) (eval₂Hom φ x ∘ b)) :
    PairVanishes f θ a b := by
  apply (map_iff _ (map_injective φ hi)).mp
  apply of_roots
  intro x hx
  simpa [Function.comp_def, eval_map] using h x hx
end PairVanishes
open Finset
lemma isIntegral_splitPower {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {a b : I → A} (ha : ∀ x, IsIntegral R (a x)) (hb : ∀ x, IsIntegral R (b x))
    (j : ℕ) (i : Fin n → I) :
    IsIntegral R (splitPower n j a b i) := by
  rw [splitPower_sum]
  exact IsIntegral.sum _ fun _ _ ↦ (IsIntegral.prod _ fun _ _ ↦ hb _).mul
    (IsIntegral.prod _ fun _ _ ↦ ha _)
lemma norm_splitPower_le_bits {K : Type*} [NormedField K] {a b : I → K} {B : ℝ}
    (ha : ∀ x, ‖a x‖ ≤ (2 : ℝ)^B) (hb : ∀ x, ‖b x‖ ≤ (2 : ℝ)^B)
    (j : ℕ) (i : Fin n → I) :
    ‖splitPower n j a b i‖ ≤ (2 : ℝ)^((B+1)*n) := by
  rw [splitPower_sum_ite, Real.rpow_mul_natCast (by norm_num),
    Real.rpow_add (by norm_num), Real.rpow_one, mul_pow, mul_comm]
  apply (norm_sum_le_of_le _ (n := fun _ ↦ ((2 : ℝ)^B)^n) ?_).trans
  · simpa using mul_le_mul_of_nonneg_right
      (show (n.choose j : ℝ) ≤ 2^n by exact_mod_cast Nat.choose_le_two_pow n j)
      (show 0 ≤ ((2 : ℝ)^B)^n by positivity)
  · intro s _
    rw [norm_prod]
    have h : (∏ _k : Fin n, (2 : ℝ)^B) = ((2 : ℝ)^B)^n := by simp
    rw [← h]
    apply prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    intro k _
    split
    · exact hb _
    · exact ha _
open Polynomial
variable [Finite I]
section
variable {R : Type*} [CommRing R]
lemma splitDot_eq_coeff (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    splitDot f j a b =
      (splitDot f 0 (C ∘ a + (X : R[X]) • (C ∘ b)) 0).coeff j := by
  let := Fintype.ofFinite I
  rw [splitDot_zero, finsetSum_coeff, splitDot_sum]
  simp [splitPower]
lemma splitDot_add (f : (Fin n → I) → ℤ) (a b : I → R) :
    splitDot f 0 (a + b) 0 = ∑ k ∈ range (n+1), splitDot f k a b := by
  let P := splitDot f 0 (C ∘ a + (X : R[X]) • (C ∘ b)) 0
  have hcoeff (j) : P.coeff j = splitDot f j a b := (splitDot_eq_coeff ..).symm
  have hd : P.natDegree < n + 1 := by
    rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hcoeff, splitDot_of_lt f hj]
  have heval : (evalRingHom 1) P = splitDot f 0 (a + b) 0 := by
    dsimp only [P]
    rw [map_splitDot]
    congr 1 <;> ext <;> simp
  rw [← heval, coe_evalRingHom, eval_eq_sum_range' hd]
  simp [hcoeff]
lemma splitDot_translate (f : (Fin n → I) → ℤ) (j : ℕ) (a e b : I → R) :
    splitDot f j (a + e) b = ∑ k ∈ range (n+1),
      (splitDot f k (C ∘ a) (C ∘ e + (X : R[X]) • (C ∘ b))).coeff j := by
  have h : C ∘ (a + e) = C ∘ a + C ∘ e := by funext; simp
  rw [splitDot_eq_coeff, h, add_assoc, splitDot_add, finsetSum_coeff]
lemma PairVanishes.add_base {f : (Fin n → I) → ℤ} {θ : ℝ} {a b : I → R}
    (h : PairVanishes f θ a b) (t : R) :
    PairVanishes f θ a (b + t • a) := by
  intro j hj
  have hf : C ∘ a + (X : R[X]) • (C ∘ (b + t • a)) =
      (1 + X * C t) • (C ∘ a) + (X : R[X]) • (C ∘ b) := by
    funext
    simp
    ring
  rw [splitDot_eq_coeff, hf, splitDot_add, finsetSum_coeff]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [splitDot_smul_right, splitDot_smul_left, ← map_splitDot, coeff_X_pow_mul']
  split_ifs with hk
  · rw [h k ((Nat.cast_le.mpr hk).trans hj)]
    simp
  · rfl
lemma coeff_splitDot (f : (Fin n → I) → ℤ) (k j : ℕ) (a e b : I → R)
    [Fintype (Fin n → I)] :
    (splitDot f k (C ∘ a) (C ∘ e + (X : R[X]) • (C ∘ b))).coeff j =
      ∑ i, (f i : R) * ∑ s ∈ univ.powersetCard k,
        (∑ t ∈ s.powersetCard j, (∏ l ∈ t, b (i l)) * ∏ l ∈ s \ t, e (i l)) *
          ∏ l ∈ univ \ s, a (i l) := by
  simp only [splitDot_sum, splitPower_sum, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
    smul_eq_mul, finsetSum_coeff, coeff_intCast_mul, ← map_prod C, coeff_mul_C]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((f i : R) * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [coeff_prod_affine s (fun l ↦ e (i l)) (fun l ↦ b (i l))]
end
lemma PairVanishes.rev_dir {K : Type*} [Field K] [Infinite K] {f : (Fin n → I) → ℤ}
    {θ : ℝ} {a b e : I → K} (h : ∀ t : K, PairVanishes f θ a (b + t • e)) :
    PairVanishes f θ (C ∘ a) (C ∘ e + (X : K[X]) • (C ∘ b)) := by
  intro j hj
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.finite_singleton (0 : K)).infinite_compl.mono
  intro z hz
  change z ≠ 0 at hz
  have h' : PairVanishes f θ a (e + z • b) := by
    simpa [smul_add, smul_smul, hz, add_comm] using (h z⁻¹).smul_right z
  change (evalRingHom z) _ = 0
  rw [map_splitDot]
  convert h' j hj using 2 <;> funext <;> simp
  exact mul_comm _ _
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.HermiteMatrix
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
open Polynomial OAI.NumberTheory.ABC.Transport.Hermite OAI.NumberTheory.Transcendence.Tensor.Dual
variable {m ν : ℕ} {R T : Type*} [CommRing R] [CommRing T]
private def baseFactor (R : Type*) [CommRing R] (j k : Slot m ν) : R[X] :=
  if k.1 ≠ j.1 ∨ k.2 < j.2 then X - C (k.1.val : R) else 1
private lemma fundamental_eq (j : Slot m ν) :
    fundamental R j = ∏ k, baseFactor R j k := by
  rw [Fintype.prod_prod_type, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j.1)]
  unfold fundamental
  refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun k hk => ?_)
  · have h : Finset.univ.filter (· < j.2) = Finset.Iio j.2 := by ext; simp
    simp [baseFactor, ← Finset.prod_filter, h]
  · simp [baseFactor, (Finset.mem_erase.mp hk).1]
private def intercept (x y : R) (i j k : Slot m ν) : R :=
  if k.1 ≠ j.1 ∨ k.2 < j.2 then x + y * (i.1.val - (k.1.val : R)) else y
private def slope (y : R) (j k : Slot m ν) : R :=
  if k.1 ≠ j.1 ∨ k.2 < j.2 then y else 0
private lemma factor (i j k : Slot m ν) (y t : R) :
    C (intercept (y * t) y i j k) + X * C (slope y j k) =
      C y * taylorAlgHom (t + i.1.val) (baseFactor R j k) := by
  unfold intercept slope baseFactor
  split
  · rw [taylorAlgHom_apply, map_sub, taylor_X, taylor_C]
    simp only [map_add, map_sub, map_mul]
    ring
  · simp
def cleared (x y : R) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun i j => splitPower (m * ν) i.2.val (intercept x y i j)
    (slope y j) finProdFinEquiv.symm
lemma map_cleared (f : R →+* T) (x y : R) :
    (cleared (m := m) (ν := ν) x y).map f = cleared (f x) (f y) := by
  ext i j
  have hl : f ∘ intercept x y i j = intercept (f x) (f y) i j := by
    funext k
    simp [intercept, apply_ite f]
  have hr : f ∘ slope y j = slope (f y) j := by
    funext k
    simp [slope, apply_ite f]
  rw [Matrix.map_apply, cleared, cleared, Matrix.of_apply, Matrix.of_apply, map_splitPower,
    hl, hr]
lemma cleared_eq {x y t : R} (h : y * t = x) :
    cleared (m := m) (ν := ν) x y = (y ^ (m * ν)) • matrix t := by
  subst x
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, matrix, Matrix.of_apply, sample_apply, cleared,
    Matrix.of_apply, splitPower,
    Equiv.prod_comp _ (fun k => C (intercept (y * t) y i j k) + X * C (slope y j k))]
  simp_rw [factor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← fundamental_eq,
    taylorAlgHom_apply, ← map_pow, coeff_C_mul]
  simp [Slot]
open NumberField
variable {K : Type} [Field K]
lemma det_cleared_ne [CharZero K] (x y : 𝓞 K) (hy : y ≠ 0) :
    (cleared (m := m) (ν := ν) x y).det ≠ 0 := by
  let f := algebraMap (𝓞 K) K
  have hn : f y ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hy
  have h : f y * (f x / f y) = f x := mul_div_cancel₀ _ hn
  intro he
  have hz := congrArg f he
  rw [f.map_det, map_zero] at hz
  change ((cleared (m := m) (ν := ν) x y).map f).det = 0 at hz
  rw [map_cleared, cleared_eq h, Matrix.det_smul] at hz
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hn))
    (det_ne_zero (fun _ _ e => Fin.ext (Nat.cast_injective e)) _) hz
variable {H : ℝ}
private lemma node_bound (i j : Fin m) :
    ‖(i.val : ℂ) - j.val‖ ≤ (m : ℝ) := by
  have b (k : Fin m) : (k.val : ℝ) < m := by exact_mod_cast k.isLt
  have n (k : Fin m) : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [n i, b j], by linarith only [n j, b i]⟩
private lemma entry_bound (x y : ℂ) (hx : ‖x‖ ≤ Real.exp H) (hy : ‖y‖ ≤ Real.exp H)
    (i j : Slot m ν) :
    ‖cleared x y i j‖ ≤ ((2 + m) * Real.exp H * 2) ^ (m * ν) := by
  let A := (2 + m) * Real.exp H
  have ha : 0 < A := by unfold A; positivity
  let B := Real.logb 2 A
  have e : (2 : ℝ)^B = A := Real.rpow_logb (by norm_num) (by norm_num) ha
  have by' : ‖y‖ ≤ A :=
    hy.trans (le_mul_of_one_le_left (by positivity)
      (by linarith only [Nat.cast_nonneg (α := ℝ) m]))
  refine (norm_splitPower_le_bits (a := intercept x y i j) (b := slope y j) (B := B)
    ?_ ?_ _ _).trans ?_
  · intro k
    rw [e, intercept]
    split
    · refine (norm_add_le ..).trans ?_
      rw [norm_mul]
      refine (add_le_add hx
        (mul_le_mul hy (node_bound ..) (norm_nonneg _) (by positivity))).trans ?_
      dsimp [A]
      linarith only [Real.exp_pos H]
    · exact by'
  · intro k
    rw [e, slope]
    split
    · exact by'
    · simpa using ha.le
  · rw [Real.rpow_mul_natCast (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one, e]
lemma row_cleared (x y : 𝓞 K) (hH : 0 ≤ H)
    (h : ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) :
    RowCost K (cleared (m := m) (ν := ν) x y) (10 * m * ν * (Real.log (2 + m) + H)) := by
  intro v i
  let A := (2 + m) * Real.exp H
  have ha : 2 ≤ A :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hH))
  have unit (j : Slot m ν) : v (cleared x y i j : 𝓞 K) ≤ (A * 2) ^ (m * ν) := by
    let f := v.embedding.comp (algebraMap (𝓞 K) K)
    rw [← v.norm_embedding_eq]
    change ‖(cleared x y).map f i j‖ ≤ _
    rw [map_cleared]
    apply entry_bound
    · exact (v.norm_embedding_eq _).trans_le (h v).1
    · exact (v.norm_embedding_eq _).trans_le (h v).2
  refine (Finset.sum_le_sum fun j _ => unit j).trans ?_
  have size : ↑(m * ν) ≤ A ^ (m * ν) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) ha _)
    exact_mod_cast (Nat.lt_two_pow_self (n := m * ν)).le
  simp only [Finset.sum_const, Finset.card_univ, Slot, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  have hpos : 0 < A := lt_of_lt_of_le (by norm_num) ha
  calc
    _ ≤ A ^ (m * ν) * (A * A) ^ (m * ν) := by gcongr
    _ ≤ _ := by
      rw [mul_pow A A, ← pow_add, ← pow_add,
        show (10 : ℝ) * m * ν = ↑(10 * (m * ν)) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_add, Real.exp_log (by positivity)]
      exact pow_le_pow_right₀ ((by norm_num : (1 : ℝ) ≤ 2).trans ha) (by omega)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.HermiteBounds
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
open Polynomial OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt Filter NumberField OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Transport.Hermite HorizontalPacket OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Transport (discrepancy)
variable {d s D m ν q : ℕ} [NeZero s] {a σ : ℝ}
private structure Fits (d : ℕ) (a σ : ℝ) (q D m ν : ℕ) : Prop where
  σpos : 0 < σ
  small : σ ≤ a / (2 * (d : ℝ)^3)
  large : (d : ℝ)^3 ≤ σ * q
  many : (ν : ℝ) ≤ σ * q
  loss : D * (4 * (d : ℝ)^2 * q) ≤ (2 * (d : ℝ)^3 * σ / a) * (m * ν)
private lemma parameters_fit (hd : 2 ≤ d) (ha : 0 < a) (ha' : a ≤ 1 / 4)
    (hσ : 0 < σ) (hσ' : σ ≤ a / (2 * (d : ℝ)^3)) :
    ∀ᶠ q : ℕ in atTop, ∀ D : ℕ, Fits d a σ q D (nodes σ D) (copies σ q) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hσ
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop ((d : ℝ)^3))] with q hq hq' D
  have hm : 2 * D / σ^2 ≤ nodes σ D := Nat.le_ceil _
  have hν : σ * q / 2 ≤ copies σ q := (Nat.div_two_lt_floor hq).le
  refine ⟨hσ, hσ', hq', Nat.floor_le (by positivity), ?_⟩
  calc
    _ = D * (2 * 2 * (d : ℝ)^2 * q) := by norm_num
    _ ≤ D * (2 * d * (d : ℝ)^2 * q) := by gcongr
    _ = (2 * (d : ℝ)^3 * σ / 1) * (2 * D / σ^2 * (σ * q / 2)) := by field_simp
    _ ≤ _ := by gcongr
variable {p : ℕ} [Fact p.Prime] {S : Shape d s}
private lemma leaks_smul {ι V : Type} [Fintype ι] {P : Packet V p} {x y : ι → V}
    {M : Matrix ι ι (ZMod p)} {ℓ : ℝ} (h : Leaks P x y M ℓ) (c : ZMod p) :
    Leaks P x y (c • M) ℓ := by
  unfold Leaks
  have e : discrepancy (P.F ∘ x) (P.F ∘ y) (c • M) =
      c • discrepancy (P.F ∘ x) (P.F ∘ y) M :=
    Matrix.ext fun _ _ => mul_assoc _ _ _
  rw [e]
  exact LowRank.smul h c
private lemma leakage (fit : Fits d a σ q D m ν)
    (P : Packet (Reduct d s p) p) (str : Supports S P a q) (large : m ≤ p)
    {g : G d (Polynomial (W p s (ZMod p)))} (curve : Horizontal S g D) (t : (W p s (ZMod p))) :
    Leaks P (fun j : Slot m ν => Unitriangular.map (evalRingHom (j.1.val : (W p s (ZMod p)))) g)
      (fun j => Unitriangular.map (evalRingHom (t + j.1.val)) g) (matrix (W.base t))
      (10 * (d : ℝ)^3 * σ / a) := by
  obtain ⟨B, hsub, hsize, hw⟩ := str.curve σ fit.σpos fit.small fit.large
  choose w wd we ws using hw g D curve 0
  let evalAt (z : ℤ) := Unitriangular.map (evalRingHom (z : (W p s (ZMod p)))) g
  let L : Line (ZMod p) P.V P.B ν (D * (4 * d^2 * q)) (4 * (d : ℝ)^3 * σ / a) :=
    { F := P.F ∘ evalAt
      π := P.π
      left_inv := fun _ => P.left_inv _
      plus := B ∘ evalAt
      sub := fun _ => hsub _
      size := fun _ => hsize _
      w := w
      degree := wd
      constantCoeff := fun b v => by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simpa only [Function.comp_apply, evalAt, Int.cast_zero, map_zero] using we b v
      samples := fun b z h lh => by
        simpa only [Function.comp_apply, evalAt, map_intCast] using ws b (z : (W p s (ZMod p))) h
          ((show (h : ℝ) + 1 ≤ ν by exact_mod_cast lh).trans fit.many) }
  have hinj : Function.Injective (fun j : Fin m => (j.val : ZMod p)) :=
    fun j k e => Fin.ext (CharP.natCast_injOn_Iio _ p
      (j.isLt.trans_le large) (k.isLt.trans_le large) e)
  obtain ⟨u, he⟩ := cast_surjective p s t
  change (u : (W p s (ZMod p))) = t at he
  subst t
  rw [map_intCast]
  suffices h : Leaks P (fun j : Slot m ν => evalAt j.1.val)
      (fun j => evalAt (u + j.1.val)) (matrix (u : ZMod p))
      (10 * (d : ℝ)^3 * σ / a) by
    simpa only [evalAt, Int.cast_natCast, Int.cast_add] using h
  refine (L.rank_bound m u hinj).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [show Fintype.card (OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) = m * ν by
    simp [OAI.NumberTheory.ABC.Transport.Hermite.Slot]]
  push_cast
  exact (add_le_add_right fit.loss _).trans (le_of_eq (by ring))
variable {K R : Type} [Field K] [CharZero K] [CommRing R] [Algebra (𝓞 K) R] {H : ℝ}
private lemma trip (fit : Fits d a σ q D m ν)
    (P : Families d s) (str : P.Strong S a q)
    {g : G d (Polynomial R)} (curve : Horizontal S g D)
    (t : R) (hH : 0 ≤ H) (x y : 𝓞 K) (hy : y ≠ 0)
    (he : algebraMap (𝓞 K) R y * t = algebraMap (𝓞 K) R x)
    (hxy : ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) :
    Trip K P (fun j : Slot m ν => Unitriangular.map (evalRingHom (j.1.val : R)) g)
      (fun j => Unitriangular.map (evalRingHom (t + j.1.val)) g)
      (10 * m * ν * (Real.log (2 + m) + H)) (10 * (d : ℝ)^3 * σ / a) := by
  refine ⟨cleared x y, Good.mk' (det_cleared_ne x y hy) (row_cleared x y hH hxy) ?_⟩
  filter_upwards [eventually_ge_atTop m] with p hp _ φ k
  have hi : residue K φ y * W.base (φ t) = residue K φ x :=
    (map_mul (W.base.comp φ) _ _).symm.trans (congrArg _ he)
  rw [map_cleared, cleared_eq hi]
  apply leaks_smul
  simpa only [← eval_map_curve, map_natCast, map_add, map_mul, eval_C_matrix]
    using leakage fit _ (str p) hp ((curve.map φ).left k) (φ t)
theorem interpolationBound : InterpolationBound := by
  intro d s _ S a σ hd ha ha' hσ hσ'
  filter_upwards [parameters_fit hd ha ha' hσ hσ'] with q hq
  rintro P str K _ _ R _ _ D g curve t H hH ⟨x, y, hy, he, hxy⟩
  refine ⟨trip (hq D) P str curve t hH x y hy he hxy, ?_⟩
  have back := trip (hq D) P str (curve.translate t) (-t) hH (-x) y hy
    (by rw [mul_neg, he, map_neg]) (fun v => by
      simpa [← v.norm_embedding_eq] using hxy v)
  simpa only [eval_taylor_curve, ← add_comm t, add_neg_cancel_left] using back
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Transport
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
theorem shiftBound : ShiftBound :=
  of_hermite AlgebraicTransport.Hermite.interpolationBound
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Robustness
noncomputable section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Polar OAI.NumberTheory.ABC.Decoder Filter
def Robust {d s p : ℕ} [NeZero d] [Fact p.Prime]
    (P : Packet (Reduct d s p) p) (a : ℝ) (q : ℕ) : Prop :=
  ∀ {n : ℕ} {σ L Alt Row Col : Type}
    [Fintype σ] [Fintype Row] [DecidableEq Col]
    {A : Fin n → σ → ℤ}
    {z : L → σ → W p s (ZMod p)} {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
    {D degree radius β : ℝ},
    Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)) →
    (∀ target, HasCert z S first target degree radius) →
    0 ≤ D → degree ≤ D → 0 ≤ β →
    (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius →
    HasDecode β S first P.π
      (fun i j mask => P.F (mask * central d (∑ x, (A j x : W p s (ZMod p)) * z i x)))
def RobustPacketExistence : Prop :=
  ∀ {d s : ℕ} [NeZero d] [NeZero s] (S : Shape d s), 2 ≤ s →
    ∀ (a : ℝ), 0 < a → a ≤ 1/4 →
      ∀ᶠ q : ℕ in atTop, ∃ P : Families d s,
        P.Strong S a q ∧ ∀ (p : ℕ) [Fact p.Prime], Robust (P p) a q
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Coordinates
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC.Decoder (Root)
variable {d s : ℕ} {B : Shape d s}
structure Slot (B : Shape d s) where
  root : Root d
  idx : Fin s
  lt : idx.val < B.jump root
  deriving DecidableEq
theorem Slot.ext {x y : Slot B} (hr : x.root = y.root) (hi : x.idx = y.idx) : x = y := by
  cases x
  cases y
  simp only at hr hi
  cases hr
  cases hi
  rfl
instance : Fintype (Slot B) := Fintype.ofInjective
  (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
def Slot.central (B : Shape d s) [NeZero d] (j : Fin s) : Slot B :=
  ⟨Root.top d, j, by simp⟩
def smallWt (p : ℕ) (v : Slot B) : ℝ :=
  (p : ℝ)^v.idx.val
def carnot (p : ℕ) (v : Slot B) : ℝ :=
  v.root.step * smallWt p v
abbrev Ambient (p : ℕ) (B : Shape d s) (q : ℕ) :=
  {m : Slot B →₀ ℕ // Finsupp.weight (carnot p) m ≤ 4 * (d:ℝ)^2 * q * (p:ℝ)^(s-1)}
abbrev Aperture (p : ℕ) (B : Shape d s) (q : ℕ) (a : ℝ) :=
  {m : Slot B →₀ ℕ // Finsupp.weight (smallWt p) m ≤ a * q * (p:ℝ)^(s-1)}
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder (G central)
variable {d s : ℕ}
def centerVar (p : ℕ) (B : Shape d s) [NeZero d] :
    W p s (MvPolynomial (Slot B) (ZMod p)) :=
  W.mk fun j => X (Slot.central B j)
structure Orbit (p : ℕ) (B : Shape d s) [NeZero d] [Fact p.Prime] [NeZero s] where
  point : Reduct d s p → Slot B → MvPolynomial (Slot B) (ZMod p)
  tri g (n m : Slot B →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      (aeval (point g) (monomial n (1 : ZMod p))).coeff m = if n = m then 1 else 0
  center (g : Reduct d s p) : ∃ θ : W p s (MvPolynomial (Slot B) (ZMod p)),
    WDeg (carnot p) d θ ∧ ∀ y : W p s (ZMod p),
      W.map (aeval (point (g * central d y))) θ
        = W.map C y + centerVar p B
  curve (g : G d (Polynomial (W p s (ZMod p)))) (D : ℕ) (hg : Horizontal B g D)
      (t : W p s (ZMod p)) :
    ∃ path : Slot B → MvPolynomial (Option (Slot B)) (ZMod p),
      (∀ v, Deg (fun j => Option.elim j 1 (carnot p)) (D * carnot p v) (path v)) ∧
      (∀ v, aeval (fun j => Option.elim j (C (W.base t)) X) (path v) =
        point (Unitriangular.map (Polynomial.evalRingHom t) g) v) ∧
      ∀ x : W p s (ZMod p), ∃ change : Slot B → MvPolynomial (Option (Slot B)) (ZMod p),
        (∀ v, Low (fun j => Option.elim j 1 (smallWt p)) (smallWt p v) (change v)) ∧
        ∀ v, aeval (fun j => Option.elim j (C (W.base x) + X none)
          (fun u => X (some u))) (path v) =
            aeval change (point (Unitriangular.map (Polynomial.evalRingHom x) g) v)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Cosets
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
open OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder hiding Slot smallWt carnot
open OAI.NumberTheory.ABC.Decoder.NormalForm (lo hi slot_lo slot_hi lo_add_hi lo_hi_add)
variable {p d s : ℕ} [Fact p.Prime]
  {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
variable {B : Shape d s} {l h : G d (W p s R)}
section
def IsL (B : Shape d s) (l : G d (W p s R)) : Prop :=
  ∀ (r : Root d) (j : Fin s), B.jump r ≤ j.val → (entry l r).slot j = 0
def IsH (B : Shape d s) (h : G d (W p s R)) : Prop :=
  ∀ r : Root d, W.Starts (B.jump r) (entry h r)
theorem IsH.one : IsH B (1 : G d (W p s R)) := by
  intro r
  rw [entry_one]
  exact W.Starts.zero
theorem IsL.map (hl : IsL B l) (f : F) : IsL B (Unitriangular.map (W.map f) l) := by
  intro r j hj
  rw [entry_map, W.slot_map, hl r j hj, map_zero]
theorem IsH.map (hh : IsH B h) (f : F) : IsH B (Unitriangular.map (W.map f) h) := by
  intro r j hj
  rw [entry_map, W.slot_map, hh r j hj, map_zero]
theorem IsL.central_mul [NeZero d] (hl : IsL B l) (y : W p s R) :
    IsL B (central d y * l) := by
  intro r j hj
  have h : Root.top d ≠ r := by
    rintro rfl
    rw [B.jump_top] at hj
    exact j.isLt.not_ge hj
  rw [entry_central_mul, ite_eq_right h, zero_add, hl r j hj]
theorem IsH.mul [CharP R p] {h₁ h₂ : G d (W p s R)}
    (hh₁ : IsH B h₁) (hh₂ : IsH B h₂) : IsH B (h₁ * h₂) := by
  intro r
  rw [entry_mul]
  refine ((hh₁ r).add (hh₂ r)).add (W.Starts.sum fun k _ => ?_)
  rw [← B.jump_add r k]
  exact (hh₁ _).mul (hh₂ _)
end
def splice (B : Shape d s) (g : G d (W p s R)) (r : Root d) : W p s R :=
  entry g r - ∑ k, lo (B.jump (r.left k)) (splice B g (r.left k)) *
    hi (B.jump (r.right k)) (splice B g (r.right k))
termination_by r.step
decreasing_by
  · exact r.step_left_lt k
  · exact r.step_right_lt k
theorem splice_eq (g : G d (W p s R)) (r : Root d) :
    splice B g r = entry g r - ∑ k, lo (B.jump (r.left k)) (splice B g (r.left k)) *
      hi (B.jump (r.right k)) (splice B g (r.right k)) := by
  rw [splice]
def N (B : Shape d s) (g : G d (W p s R)) : G d (W p s R) :=
  G.ofEntry fun r => lo (B.jump r) (splice B g r)
def tail (B : Shape d s) (g : G d (W p s R)) : G d (W p s R) :=
  G.ofEntry fun r => hi (B.jump r) (splice B g r)
theorem entry_N (g : G d (W p s R)) (r : Root d) :
    entry (N B g) r = lo (B.jump r) (splice B g r) :=
  entry_ofEntry _ _
theorem entry_tail (g : G d (W p s R)) (r : Root d) :
    entry (tail B g) r = hi (B.jump r) (splice B g r) :=
  entry_ofEntry _ _
theorem isL_N (B : Shape d s) (g : G d (W p s R)) : IsL B (N B g) := by
  intro r j hj
  rw [entry_N, slot_lo, ite_eq_right hj.not_gt]
theorem isH_tail (B : Shape d s) (g : G d (W p s R)) : IsH B (tail B g) := by
  intro r j hj
  rw [entry_tail, slot_hi, ite_eq_left hj]
theorem factor (B : Shape d s) (g : G d (W p s R)) : N B g * tail B g = g := by
  apply entry_ext
  intro r
  rw [entry_mul]
  simp only [entry_N, entry_tail]
  rw [lo_add_hi, splice_eq, sub_add_cancel]
theorem splice_mul (hl : IsL B l) (hh : IsH B h) (r : Root d) :
    splice B (l * h) r = entry l r + entry h r := by
  induction r using (measure Root.step).wf.induction with
  | h r ih =>
    rw [splice_eq, entry_mul, add_sub_assoc, add_eq_left, sub_eq_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [ih _ (r.step_left_lt k), ih _ (r.step_right_lt k),
      (lo_hi_add (hl _) (hh _)).1, (lo_hi_add (hl _) (hh _)).2]
theorem N_unique (hl : IsL B l) (hh : IsH B h) : N B (l * h) = l := by
  apply entry_ext
  intro r
  rw [entry_N, splice_mul hl hh, (lo_hi_add (hl _) (hh _)).1]
theorem tail_unique (hl : IsL B l) (hh : IsH B h) : tail B (l * h) = h := by
  have hf := factor B (l * h)
  rw [N_unique hl hh] at hf
  exact mul_left_cancel hf
theorem map_N (f : F) (g : G d (W p s R)) :
    Unitriangular.map (W.map f) (N B g) = N B (Unitriangular.map (W.map f) g) := by
  have hf := N_unique ((isL_N B g).map f) ((isH_tail B g).map f)
  rw [← map_mul, factor] at hf
  exact hf.symm
theorem IsL.N_eq_self (hl : IsL B l) : N B l = l := by
  simpa only [mul_one] using N_unique hl .one
section
variable [CharP R p]
theorem N_mul_right (g : G d (W p s R)) (hh : IsH B h) : N B (g * h) = N B g := by
  have hf := N_unique (isL_N B g) ((isH_tail B g).mul hh)
  rw [← mul_assoc, factor] at hf
  exact hf
@[simp] theorem N_mul_N (g g' : G d (W p s R)) : N B (g * N B g') = N B (g * g') := by
  rw [← N_mul_right _ (isH_tail B g'), mul_assoc, factor]
end
def coords (B : Shape d s) (g : G d (W p s R)) (v : Slot B) : R :=
  (entry g v.root).slot v.idx
def cell (p : ℕ) [Fact p.Prime] (x : Slot B → R) : G d (W p s R) :=
  G.ofEntry fun r =>
    W.mk fun j => if h : j.val < B.jump r then x ⟨r, j, h⟩ else 0
theorem slot_cell (x : Slot B → R) (r : Root d) (j : Fin s) :
    (entry (cell p x) r).slot j = if h : j.val < B.jump r then x ⟨r, j, h⟩ else 0 := by
  rw [cell, entry_ofEntry]
theorem isL_cell (x : Slot B → R) : IsL B (cell p x) := by
  intro r j hj
  rw [slot_cell, dite_eq_right hj.not_gt]
@[simp] theorem coords_cell (x : Slot B → R) : coords B (cell p x) = x := by
  funext v
  rw [coords, slot_cell, dite_eq_left v.lt]
theorem IsL.cell_coords (hl : IsL B l) : cell p (coords B l) = l := by
  apply entry_ext
  intro r
  apply W.ext
  intro j
  rw [slot_cell]
  split
  · rfl
  · next h => exact (hl _ _ (not_lt.mp h)).symm
@[simp] theorem N_cell (x : Slot B → R) : N B (cell p x) = cell p x :=
  (isL_cell x).N_eq_self
@[simp] theorem cell_coords_N (g : G d (W p s R)) :
    cell p (coords B (N B g)) = N B g :=
  (isL_N B _).cell_coords
theorem map_coords (f : F) (g : G d (W p s R)) (v : Slot B) :
    f (coords B g v) = coords B (Unitriangular.map (W.map f) g) v := rfl
theorem map_cell (f : F) (x : Slot B → R) :
    Unitriangular.map (W.map f) (cell p x) = cell p (fun v => f (x v)) := by
  apply entry_ext
  intro r
  apply W.ext
  intro j
  rw [entry_map, W.slot_map, slot_cell, slot_cell]
  split
  · rfl
  · rw [map_zero]
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Weights
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder hiding Slot smallWt carnot
open OAI.NumberTheory.ABC.Decoder.NormalForm (lo hi slot_lo slot_hi)
variable {σ R : Type*} [CommRing R]
variable {p d s : ℕ} [Fact p.Prime]
def HasDegree (w : σ → ℝ) (D : ℝ) (g : G d (W p s (MvPolynomial σ R))) : Prop :=
  ∀ r : Root d, WDeg w (D * r.step) (entry g r)
def IsSmall (w : σ → ℝ) (g : G d (W p s (MvPolynomial σ R))) : Prop :=
  ∀ r : Root d, WLow w 1 (entry g r)
variable {B : Shape d s} {D : ℝ} {w : σ → ℝ} {g h : G d (W p s (MvPolynomial σ R))}
theorem degree_N {e : Root d → ℝ}
    (hg : ∀ r, WDeg w (e r) (entry g r))
    (hd : ∀ (r : Root d) k, e (r.left k) + e (r.right k) ≤ e r) :
    ∀ r, WDeg w (e r) (entry (N B g) r) := by
  have hlo {x : W p s (MvPolynomial σ R)} {e} (hx : WDeg w e x) (n) : WDeg w e (lo n x) := by
    intro j; rw [slot_lo]
    split
    · exact hx j
    · exact Deg.zero
  have hhi {x : W p s (MvPolynomial σ R)} {e} (hx : WDeg w e x) (n) : WDeg w e (hi n x) := by
    intro j; rw [slot_hi]
    split
    · exact Deg.zero
    · exact hx j
  have bound (r) : WDeg w (e r) (splice B g r) := by
    induction r using (measure Root.step).wf.induction with
    | h r ih =>
      rw [splice_eq]
      refine (hg r).sub (WDeg.sum fun k _ => ?_)
      exact ((hlo (ih _ (r.step_left_lt k)) _).mul
        (hhi (ih _ (r.step_right_lt k)) _)).mono (hd r k)
  intro r
  rw [entry_N]
  exact hlo (bound r) _
theorem HasDegree.normal (hg : HasDegree w D g) : HasDegree w D (N B g) := by
  apply degree_N hg
  intro r k
  rw [← mul_add, ← Nat.cast_add, r.step_add]
theorem IsSmall.normal (hg : IsSmall w g) : IsSmall w (N B g) := by
  simp only [IsSmall, wlow_iff_wdeg_neg] at *
  apply degree_N hg
  intros
  norm_num
variable {x : Slot B → MvPolynomial σ R}
theorem HasDegree.mul (hg : HasDegree w D g) (hh : HasDegree w D h) :
    HasDegree w D (g * h) := by
  intro r
  rw [entry_mul]
  refine ((hg r).add (hh r)).add (WDeg.sum fun k _ => ?_)
  rw [← r.step_add k, Nat.cast_add, mul_add]
  exact (hg _).mul (hh _)
theorem HasDegree.onSlot (hg : HasDegree w D g) (v : Slot B) :
    Deg w (D * carnot p v) (coords B g v) := by
  simpa only [mul_assoc, carnot, coords, smallWt] using hg v.root v.idx
theorem hasDegree_cell (hx : ∀ v, Deg w (D * carnot p v) (x v)) :
    HasDegree w D (cell p x) := by
  intro r j
  rw [slot_cell]
  split
  next h => simpa only [mul_assoc, carnot, smallWt] using hx ⟨r, j, h⟩
  · exact Deg.zero
theorem IsSmall.mul (hg : IsSmall w g) (hh : IsSmall w h) :
    IsSmall w (g * h) := by
  intro r
  rw [entry_mul]
  refine ((hg r).add (hh r)).add (WLow.sum fun k _ => ?_)
  exact ((hg _).mul (hh _)).mono (by norm_num)
theorem IsSmall.onSlot (hg : IsSmall w g) (v : Slot B) :
    Low w (smallWt p v) (coords B g v) := by
  simpa only [one_mul, smallWt, coords] using hg v.root v.idx
theorem isSmall_cell (hx : ∀ v, Low w (smallWt p v) (x v)) :
    IsSmall w (cell p x) := by
  intro r j
  rw [slot_cell, one_mul]
  split
  next h => exact hx ⟨r, j, h⟩
  · exact Low.zero
def smallIdeal (hw : ∀ i, 0 ≤ w i) : Ideal (W p s (MvPolynomial σ R)) := {
  carrier := {y | WLow w 1 y}, add_mem' := WLow.add
  zero_mem' := WLow.zero
  smul_mem' := by
    intro x y hy
    change WLow w 1 (x * y)
    rw [← zero_add (1 : ℝ)]
    exact (WLow.any hw).mul hy
}
theorem small_iff (hw : ∀ i, 0 ≤ w i) :
    IsSmall w g ↔ Unitriangular.map (Ideal.Quotient.mk (smallIdeal hw)) g = 1 := by
  constructor
  · intro ha
    apply entry_ext
    intro r
    rw [entry_map, entry_one, Ideal.Quotient.eq_zero_iff_mem]
    exact ha r
  · intro ha r
    change entry g r ∈ smallIdeal hw
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← entry_map, ha, entry_one]
theorem IsSmall.conj (hg : IsSmall w g) (hw : ∀ i, 0 ≤ w i)
    (h : G d (W p s (MvPolynomial σ R))) :
    IsSmall w (h * g * h⁻¹) := by
  rw [small_iff hw, map_mul, map_mul, map_inv, (small_iff hw).mp hg, mul_one, mul_inv_cancel]
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.WeightComparison
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Finsupp OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder (Root degreeBox)
variable {d s : ℕ} {B : Shape d s} (p : ℕ)
theorem Slot.card_le (B : Shape d s) : Fintype.card (Slot B) ≤ d^3 := by
  calc
    _ ≤ Fintype.card (Root d × Fin s) := Fintype.card_le_of_injective
      (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    _ ≤ _ := by
      rw [Fintype.card_prod, Fintype.card_fin, pow_succ]
      exact Nat.mul_le_mul (Root.card_le d) B.le
theorem smallWt_nonneg (v : Slot B) : 0 ≤ smallWt p v := by unfold smallWt; positivity
theorem smallWt_le_carnot (v : Slot B) : smallWt p v ≤ carnot p v :=
  le_mul_of_one_le_left (smallWt_nonneg ..) (by exact_mod_cast show 1 ≤ _ from v.root.step_pos)
theorem carnot_le (v : Slot B) : carnot p v ≤ d * smallWt p v :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast v.root.step_le) (smallWt_nonneg ..)
theorem weight_smallWt_le (m : Slot B →₀ ℕ) :
    weight (smallWt p) m ≤ weight (carnot p) m :=
  weight_mono (smallWt_le_carnot p) m
theorem weight_carnot_le (m : Slot B →₀ ℕ) :
    weight (carnot p) m ≤ d * weight (smallWt p) m := by
  rw [← weight_smul]
  exact weight_mono (fun v => carnot_le p v) m
variable {p} {q : ℕ} {a : ℝ}
theorem Aperture.carnot_le (ha : a ≤ 1) (m : Aperture p B q a) :
    weight (carnot p) m.val ≤ (d:ℝ)^2 * q * (p:ℝ)^(s-1) := by
  refine (weight_carnot_le ..).trans ?_
  refine (mul_le_mul_of_nonneg_left m.property (Nat.cast_nonneg d)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  have hs : (d:ℝ) ≤ d^2 := by exact_mod_cast show d ≤ d^2 by nlinarith
  gcongr
  exact (mul_le_of_le_one_right (by positivity) ha).trans hs
def Aperture.embed (ha : a ≤ 1) : Aperture p B q a ↪ Ambient p B q where
  toFun m := ⟨m.val, by
    refine (m.carnot_le ha).trans ?_
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by norm_num)⟩
  inj' _ _ h := Subtype.ext (congrArg (fun v : Ambient p B q => v.val) h)
@[simp] theorem Aperture.val_embed (ha : a ≤ 1) (m : Aperture p B q a) :
    (Aperture.embed ha m).val = m.val := rfl
instance : Nonempty (Ambient p B q) :=
  ⟨⟨0, by rw [map_zero]; positivity⟩⟩
theorem Aperture.nonempty (ha : 0 ≤ a) : Nonempty (Aperture p B q a) :=
  ⟨⟨0, by rw [map_zero]; positivity⟩⟩
variable (p) [Fact p.Prime]
theorem one_le_smallWt (v : Slot B) : 1 ≤ smallWt p v :=
  one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
theorem smallWt_le (v : Slot B) : smallWt p v ≤ (p:ℝ)^(s-1) :=
  pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    (Nat.le_pred_of_lt v.idx.isLt)
theorem one_le_carnot (v : Slot B) : 1 ≤ carnot p v :=
  (one_le_smallWt ..).trans (smallWt_le_carnot ..)
instance : Fintype (Ambient p B q) :=
  Fintype.ofInjective _ (degreeBox (one_le_carnot p) _).injective
instance : Fintype (Aperture p B q a) :=
  Fintype.ofInjective _ (degreeBox (one_le_smallWt p) _).injective
theorem Ambient.card_le :
    Fintype.card (Ambient p B q) ≤ (4 * d^2 * q * p^(s-1) + 1)^(d^3) := by
  refine le_trans (Fintype.card_le_of_injective _
    (degreeBox (one_le_carnot p) _).injective) ?_
  rw [Fintype.card_fun, Fintype.card_fin,
    ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_pow,
    ← Nat.cast_mul, Nat.floor_natCast]
  exact Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Slot.card_le B)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.PolynomialTranslates
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
namespace NormalForm
open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder hiding Slot smallWt carnot
variable {p d s : ℕ} [Fact p.Prime] (B : Shape d s)
variable {σ τ : Type} {w : σ → ℝ}
private theorem aeval_map_C (x : σ → MvPolynomial τ (ZMod p)) (y : W p s (ZMod p)) :
    W.map (aeval x) (W.map C y) = W.map C y := by
  apply W.ext
  intro j
  simp
private theorem aeval_const (x : σ → MvPolynomial τ (ZMod p)) (g : Reduct d s p) :
    Unitriangular.map (W.map (aeval (R := ZMod p) x)) (Unitriangular.map (W.map C) g) = Unitriangular.map (W.map C) g :=
  entry_ext fun _ => aeval_map_C ..
private theorem hasDegree_const (g : Reduct d s p) :
    HasDegree w 1 (Unitriangular.map (W.map C) g) := by
  intro r
  rw [entry_map, one_mul]
  exact WDeg.map_C.mono (Nat.cast_nonneg _)
private theorem hasDegree_scaled (g : Reduct d s p)
    {z : W p s (MvPolynomial σ (ZMod p))} (hz : WDeg w 1 z) :
    HasDegree w 1 (Unitriangular.scale z (Unitriangular.map (W.map C) g)) := by
  intro r
  change WDeg _ _ (z ^ r.step * W.map C (entry g r))
  refine ((hz.pow r.step).mul WDeg.map_C).mono ?_
  rw [one_mul, mul_one, add_zero]
private def translate (g : Reduct d s p) : G d (W p s (MvPolynomial (Slot B) (ZMod p))) :=
  N B (Unitriangular.map (W.map C) g * cell (B := B) p X)
private def point (g : Reduct d s p) : Slot B → MvPolynomial (Slot B) (ZMod p) :=
  coords B (translate B g)
private theorem hasDegree_translate (g : Reduct d s p) :
    HasDegree (carnot p) 1 (translate B g) :=
  ((hasDegree_const g).mul (hasDegree_cell (fun _ => Deg.X (by simp)))).normal
private theorem aeval_translate
    (g : Reduct d s p) (x : Slot B → MvPolynomial σ (ZMod p)) :
    Unitriangular.map (W.map (aeval (R := ZMod p) x)) (translate B g) =
      N B (Unitriangular.map (W.map C) g * cell p x) := by
  simp only [translate, map_N, map_mul, aeval_const, map_cell, aeval_X]
private theorem center [NeZero d] (g : Reduct d s p) :
    ∃ θ : W p s (MvPolynomial (Slot B) (ZMod p)),
      WDeg (carnot p) d θ ∧ ∀ y : W p s (ZMod p),
        W.map (aeval (point B (g * central d y))) θ = W.map C y + centerVar p B := by
  refine ⟨entry (translate B g⁻¹) (Root.top d), ?_, ?_⟩
  · simpa only [one_mul, Root.step_top] using hasDegree_translate B g⁻¹ (Root.top d)
  intro y
  rw [← entry_map, aeval_translate, point, translate, cell_coords_N, N_mul_N,
    map_inv, map_mul, map_central, mul_assoc, inv_mul_cancel_left,
    ((isL_cell _).central_mul _).N_eq_self, entry_central_mul, ite_eq_left rfl]
  congr 1
  apply W.ext
  intro j
  have hj : j.val < B.jump (Root.top d) := by rw [B.jump_top]; exact j.isLt
  rw [slot_cell, dite_eq_left hj]
  rfl
private theorem tri (g : Reduct d s p) (n m : Slot B →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      (aeval (point B g) (monomial n (1 : ZMod p))).coeff m = if n = m then 1 else 0 := by
  apply option_tri (coords B (N B (Unitriangular.scale (W.teich (X none)) (Unitriangular.map (W.map C) g) *
    cell p (fun v : Slot B => X (some v)))))
  · intro i
    rw [← one_mul (carnot p i)]
    apply HasDegree.onSlot
    apply HasDegree.normal
    apply HasDegree.mul
    · exact hasDegree_scaled g (WDeg.teich (Deg.X le_rfl))
    · exact hasDegree_cell fun _ => Deg.X (by simp)
  · intro v
    simp only [map_coords, map_N, map_mul, Unitriangular.map_scale, W.map_teich, aeval_X,
      Option.elim_none, map_zero, Unitriangular.scale_zero, one_mul,
      map_cell, Option.elim_some, N_cell, coords_cell]
  · intro v
    simp only [map_coords, map_N, map_mul, Unitriangular.map_scale, W.map_teich, aeval_X,
      Option.elim_none, map_one, Unitriangular.scale_one, aeval_const,
      map_cell, Option.elim_some, point, translate]
open Polynomial (eval₂RingHom evalRingHom)
private def run (g : G d (Polynomial (W p s (ZMod p)))) (z : W p s (MvPolynomial σ (ZMod p))) :=
  Unitriangular.map (eval₂RingHom (W.map C) z) g
private theorem run_const (g : G d (Polynomial (W p s (ZMod p)))) (t : W p s (ZMod p)) :
    run g (W.map C t : W p s (MvPolynomial σ (ZMod p))) =
      Unitriangular.map (W.map C) (Unitriangular.map (evalRingHom t) g) :=
  entry_ext fun _ => Polynomial.eval₂_hom ..
private theorem map_run {T : Type} [CommRing T] (f : W p s (MvPolynomial σ (ZMod p)) →+* T)
    (g : G d (Polynomial (W p s (ZMod p)))) (z : W p s (MvPolynomial σ (ZMod p))) :
    Unitriangular.map f (run g z) = Unitriangular.map (eval₂RingHom (f.comp (W.map C)) (f z)) g :=
  entry_ext fun _ => Polynomial.hom_eval₂ ..
private theorem aeval_run (x : σ → MvPolynomial τ (ZMod p))
    (g : G d (Polynomial (W p s (ZMod p)))) (z : W p s (MvPolynomial σ (ZMod p))) :
    Unitriangular.map (W.map (aeval (R := ZMod p) x)) (run g z) = run g (W.map (aeval x) z) := by
  have h : (W.map (aeval (R := ZMod p) x)).comp (W.map C) =
      W.map (p := p) (s := s) C :=
    RingHom.ext (aeval_map_C x)
  rw [map_run, h]
  rfl
private theorem small_run (hw : ∀ i, 0 ≤ w i)
    (g : G d (Polynomial (W p s (ZMod p)))) (x : W p s (MvPolynomial σ (ZMod p)))
    {u : W p s (MvPolynomial σ (ZMod p))} (hu : WLow w 1 u) :
    IsSmall w ((run g x)⁻¹ * run g (x + u)) := by
  have h : (Ideal.Quotient.mk (smallIdeal hw)) u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hu
  rw [small_iff hw, map_mul, map_inv, map_run, map_run, map_add, h, add_zero, inv_mul_cancel]
variable {B} {g : G d (Polynomial (W p s (ZMod p)))} {D : ℕ}
private theorem degree_run (hg : Horizontal B g D)
    {z : W p s (MvPolynomial σ (ZMod p))} (hz : WDeg w 1 z) : HasDegree w D (run g z) := by
  intro r
  rw [run, entry_map, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
  refine WDeg.sum fun i hi => (WDeg.map_C.mul (hz.pow i)).mono ?_
  rw [zero_add, mul_one]
  exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans
    ((hg.deg r).trans (Nat.le_mul_of_pos_right D r.step_pos))
variable [NeZero s]
private theorem hidden_run (hg : Horizontal B g D)
    {x z : W p s (MvPolynomial σ (ZMod p))} (hz : W.base z = W.base x) :
    IsH B ((run g x)⁻¹ * run g z) := by
  intro r
  have hs : W.Starts 1 (z - x) := by rw [W.starts_one_iff, map_sub, hz, sub_self]
  have hd := hg.dvd (W.map C) x (z - x) r
  rw [add_sub_cancel] at hd
  obtain ⟨y, hy⟩ := hd
  rw [run, run, hy]
  simpa only [mul_one] using (hs.pow (B.jump r)).mul_right y
private theorem exists_change (hg : Horizontal B g D) (x : W p s (ZMod p))
    (hw : ∀ i, 0 ≤ w i) {Δ : G d (W p s (MvPolynomial σ (ZMod p)))} (hΔ : IsSmall w Δ)
    {u z : W p s (MvPolynomial σ (ZMod p))} (hu : WLow w 1 u)
    (hz : W.base z = W.base (W.map C x + u)) :
    ∃ change : Slot B → MvPolynomial σ (ZMod p),
      (∀ v, Low w (smallWt p v) (change v)) ∧
      ∀ v, coords B (N B (run g z * Δ)) v =
        aeval change (point B (Unitriangular.map (evalRingHom x) g) v) := by
  let h := (run g (W.map C x + u))⁻¹ * run g z
  have hh : IsH B h := hidden_run hg hz
  let δ := ((run g (W.map C x))⁻¹ * run g (W.map C x + u)) * (h * Δ * h⁻¹)
  have hδ : IsSmall w δ := (small_run hw g _ hu).mul (hΔ.conj hw h)
  have he : run g z * Δ = run g (W.map C x) * δ * h := by
    simp [δ, h, mul_assoc]
  refine ⟨coords B (N B δ), hδ.normal.onSlot, ?_⟩
  intro v
  rw [he, N_mul_right _ hh, run_const, point, map_coords, aeval_translate,
    cell_coords_N, N_mul_N]
theorem nonempty_orbit (p : ℕ) [Fact p.Prime] [NeZero d] (B : Shape d s) :
    Nonempty (Orbit p B) := by
  refine ⟨⟨point B, tri B, center B, ?_⟩⟩
  intro g D hg t
  let z : W p s (MvPolynomial (Option (Slot B)) (ZMod p)) :=
    W.map C t + W.teich (X none - C (W.base t))
  refine ⟨coords B (N B (run g z * cell p (fun v : Slot B => X (some v)))), ?_, ?_, ?_⟩
  · apply HasDegree.onSlot
    apply HasDegree.normal
    apply HasDegree.mul
    · apply degree_run hg
      exact (WDeg.map_C.mono zero_le_one).add
        (WDeg.teich ((Deg.X le_rfl).sub (Deg.C zero_le_one)))
    · exact hasDegree_cell fun _ => Deg.X <| le_mul_of_one_le_left
        (zero_le_one.trans <| one_le_carnot ..) (by exact_mod_cast hg.pos)
  · intro v
    simp only [z, map_coords, map_N, map_mul, aeval_run, map_add, aeval_map_C, W.map_teich,
      map_sub, map_cell, aeval_X, Option.elim_none, Option.elim_some, aeval_C, algebraMap_eq,
      sub_self, map_zero, add_zero, run_const, point, translate]
  · intro x
    simp only [z, map_coords, map_N, map_mul, aeval_run, map_add, aeval_map_C, W.map_teich,
      map_sub, map_cell, aeval_X, Option.elim_none, Option.elim_some, aeval_C]
    refine exists_change hg x (u := W.teich (X none)) ?_ ?_ ?_ ?_
    · rintro (_ | j)
      · exact zero_le_one
      · exact smallWt_nonneg ..
    · exact isSmall_cell fun _ => Low.X le_rfl
    · exact WLow.teich (Low.X le_rfl)
    · simp
end NormalForm
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.OrbitFrame
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC MvPolynomial
variable {p d s : ℕ} {B : Shape d s} [Fact p.Prime] [NeZero d] [NeZero s]
def Orbit.pointMat (o : Orbit p B) (q : ℕ) (g : Reduct d s p) :
    Matrix (Ambient p B q) (Ambient p B q) (ZMod p) :=
  .of fun u v => (aeval (o.point g) (monomial u.val (1 : ZMod p))).coeff v.val
def testProj (p : ℕ) (B : Shape d s) (q : ℕ) (a : ℝ) :
    Matrix (Aperture p B q a) (Ambient p B q) (ZMod p) :=
  .of fun b v => if b.val = v.val then 1 else 0
omit [NeZero d] [NeZero s] in
theorem testProj_apply {q : ℕ} {a : ℝ} (ha : a ≤ 1)
    (b : Aperture p B q a) (v : Ambient p B q) :
    testProj p B q a b v = if Aperture.embed ha b = v then 1 else 0 := by
  rw [testProj, Matrix.of_apply]
  exact if_congr (Subtype.coe_inj (a := Aperture.embed ha b)) rfl rfl
structure FrameData (o : Orbit p B) (q : ℕ) (a : ℝ) where
  nonempty : Nonempty (Aperture p B q a)
  frame : Reduct d s p → Matrix (Ambient p B q) (Aperture p B q a) (ZMod p)
  left_inv (g : Reduct d s p) : testProj p B q a * frame g = 1
  liftAmbient (g : Reduct d s p)
      (P : Matrix (Ambient p B q) (Aperture p B q a) (ZMod p)) :
    ∃ Q, P = o.pointMat q g * Q ∧
      (P = frame g → ∀ v : Ambient p B q,
        a * q * (p : ℝ)^(s-1) < Finsupp.weight (smallWt p) v.val → ∀ b, Q v b = 0)
def FrameData.packet {o : Orbit p B} {q : ℕ} {a : ℝ}
    (fr : FrameData o q a) : Decoder.Packet (Reduct d s p) p where
  V := Ambient p B q
  B := Aperture p B q a
  inhB := fr.nonempty
  π := testProj p B q a
  F := fr.frame
  left_inv := fr.left_inv
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Dimensions
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Finsupp
variable {d s q : ℕ} {B : Shape d s} (p : ℕ) [Fact p.Prime] {a : ℝ}
theorem Ambient.pop :
    Fintype.card (Ambient p B q) ≤ (4 * d^2 * q * p^d + 1)^(d^3) := by
  apply (Ambient.card_le _).trans
  have : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  gcongr
  exact (Nat.sub_le ..).trans B.le
private theorem ratio
    {I : Type*} [Fintype I]
    (ha : 0 < a) {C : ℝ} (hC : 1 ≤ C)
    {f : I → (Slot B →₀ ℕ)} (hf : Function.Injective f)
    {r : ℝ} (hd : ∀ i, weight (smallWt p) (f i) ≤ r * (p:ℝ)^(s-1))
    (hcost : r + (d:ℝ)^3 ≤ a * q * C) :
    (Fintype.card I : ℝ) ≤ C^(d^3 : ℕ) * Fintype.card (Aperture p B q a) := by
  apply le_trans (b := C^Fintype.card (Slot B) * Fintype.card (Aperture p B q a)) _ (by
    gcongr
    exact Slot.card_le B)
  refine OAI.NumberTheory.ABC.Decoder.count_ratio (smallWt_nonneg p) hf (by positivity) (zero_lt_one.trans_le hC) ?_
  intro i
  calc
    _ ≤ r * (p:ℝ)^(s-1) + Fintype.card (Slot B) * (p:ℝ)^(s-1) :=
      (add_le_add) (hd i) (by
        simpa using Finset.sum_le_sum (s := Finset.univ) fun (v : Slot B) _ => smallWt_le p v)
    _ ≤ (a * q * C) * (p:ℝ)^(s-1) := by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ((add_le_add le_rfl ?_).trans hcost) (by positivity)
      exact_mod_cast Slot.card_le B
    _ = _ := mul_right_comm _ _ _
variable [NeZero d]
theorem Ambient.dim (ha : 0 < a) (ha' : a ≤ 1) (hq : d^3 ≤ q) :
    (Fintype.card (Ambient p B q) : ℝ) ≤
      (8 * (d:ℝ)^2 / a)^(d^3 : ℕ) * Fintype.card (Aperture p B q a) := by
  have h1 : 1 ≤ (d:ℝ)^2 := one_le_pow₀ (by exact_mod_cast NeZero.pos d)
  refine ratio p ha ((le_div_iff₀ ha).2 (by linarith))
    (f := Subtype.val) Subtype.val_injective (r := 4 * (d:ℝ)^2 * q)
    (fun m => (weight_smallWt_le ..).trans m.property) ?_
  calc
    _ ≤ 4 * (d:ℝ)^2 * q + 4 * d^2 * q :=
      (add_le_add) le_rfl ((show (d:ℝ)^3 ≤ q by exact_mod_cast hq).trans
        (le_mul_of_one_le_left (by positivity) (by linarith)))
    _ = _ := by field_simp; ring
private theorem power_near_one {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : n * x ≤ 1) :
    (1+x)^n ≤ 1 + 2 * (n * x) := by
  have h0 : 0 ≤ n * x := by positivity
  calc
    _ ≤ Real.exp x ^ n := pow_le_pow_left₀ (by positivity) (by
      rw [add_comm]
      exact Real.add_one_le_exp x) n
    _ = Real.exp (n * x) := (Real.exp_nat_mul ..).symm
    _ ≤ _ := (Real.exp_le_two_add_div_two_sub h0 (by linarith)).trans (by
      rw [div_le_iff₀ (by linarith)]
      nlinarith)
theorem Aperture.grow {σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hσ' : σ ≤ a / (2 * (d:ℝ)^3)) (hq : (d:ℝ)^3 ≤ σ * q) :
    (Fintype.card (Aperture p B q (a + σ)) : ℝ) ≤
      (1 + 4 * (d:ℝ)^3 * σ / a) * Fintype.card (Aperture p B q a) := by
  have hs : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  rw [le_div_iff₀ (by positivity)] at hσ'
  have h1 : 1 ≤ 1 + 2 * σ / a := le_add_of_nonneg_right (by positivity)
  have hcost : (a + σ) * q + (d:ℝ)^3 ≤ a * q * (1 + 2 * σ / a) := by
    exact (add_le_add le_rfl hq).trans_eq (by field_simp; ring)
  refine (ratio p ha h1 (f := Subtype.val) Subtype.val_injective
    (fun (m : Aperture p B q (a + σ)) => m.property) hcost).trans ?_
  refine mul_le_mul_of_nonneg_right
    ((power_near_one (by positivity) ?_).trans_eq ?_) (by positivity)
  · push_cast
    rwa [← mul_div_assoc, div_le_one ha, ← mul_assoc,
      mul_comm _ σ, mul_comm _ 2]
  · push_cast
    ring
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Frames
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit
open MvPolynomial
variable {p d s : ℕ} {B : Shape d s} [Fact p.Prime] [NeZero d] [NeZero s] (o : Orbit p B)
  (q : ℕ) (a : ℝ) (g : Reduct d s p)
def gen (m : Slot B →₀ ℕ) (v : Ambient p B q) : ZMod p :=
  (aeval (o.point g) (monomial v.val (1 : ZMod p))).coeff m
def packetSpan : Submodule (ZMod p) (Ambient p B q → ZMod p) :=
  Submodule.span _ (Set.range fun b : Aperture p B q a => o.gen q g b.val)
theorem finrank_packetSpan_le :
    Module.finrank (ZMod p) (o.packetSpan q a g) ≤ Fintype.card (Aperture p B q a) :=
  finrank_range_le_card (R := ZMod p) _
theorem gen_mem (m : Slot B →₀ ℕ)
    (hm : Finsupp.weight (smallWt p) m ≤ a * q * (p : ℝ)^(s-1)) :
    o.gen q g m ∈ o.packetSpan q a g :=
  Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
theorem packetSpan_mono {a a' : ℝ} (ha : a ≤ a') :
    o.packetSpan q a g ≤ o.packetSpan q a' g := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, rfl⟩
  exact o.gen_mem _ _ _ _ (b.property.trans (by gcongr))
theorem frame_col_mem (fr : FrameData o q a) (b : Aperture p B q a) :
    (fr.frame g).col b ∈ o.packetSpan q a g := by
  obtain ⟨Q, hQ, hz⟩ := fr.liftAmbient g (fr.frame g)
  have : (fr.frame g).col b = ∑ v, Q v b • o.gen q g v.val := by
    funext u
    rw [hQ, Matrix.col_apply, Matrix.mul_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun v _ => mul_comm ((o.pointMat q g) u v) _
  rw [this]
  refine Submodule.sum_mem _ fun v _ => ?_
  by_cases h : Finsupp.weight (smallWt p) v.val ≤ a * q * (p : ℝ)^(s-1)
  · exact Submodule.smul_mem _ _ (o.gen_mem q a g v.val h)
  · rw [hz rfl v (lt_of_not_ge h) b, zero_smul]
    exact Submodule.zero_mem _
private theorem triangular :
    Matrix.BlockUnitriangular (o.pointMat q g)
      (fun v => OrderDual.toDual (Finsupp.weight (carnot p) v.val)) := by
  intro u v h
  have huv : Finsupp.weight (carnot p) u.val ≤ Finsupp.weight (carnot p) v.val :=
    le_of_not_gt h
  rw [pointMat, Matrix.of_apply, o.tri g _ _ huv, Matrix.one_apply]
  exact if_congr Subtype.coe_inj rfl rfl
open Matrix
private theorem compressed_mul_inv (ha : a ≤ 1) :
    let C := testProj p B q a * o.pointMat q g * (testProj p B q a)ᵀ
    C * C⁻¹ = 1 := by
  intro C
  have e : C = (o.pointMat q g).submatrix (Aperture.embed ha) (Aperture.embed ha) := by
    ext
    simp [C, Matrix.mul_apply, testProj_apply ha]
  rw [e]
  exact ((triangular o q g).submatrix (Aperture.embed ha).injective).mul_inv
theorem exists_frameData (ha₀ : 0 ≤ a) (ha : a ≤ 1) : Nonempty (FrameData o q a) := by
  let M := o.pointMat q
  let S := testProj p B q a
  let C (g : Reduct d s p) := S * M g * Sᵀ
  let L (g : Reduct d s p) := Sᵀ * (C g)⁻¹
  refine ⟨{
    nonempty := Aperture.nonempty ha₀
    frame g := M g * L g
    left_inv := ?_
    liftAmbient := ?_
  }⟩
  · intro g
    rw [← Matrix.mul_assoc]
    unfold L
    rw [← Matrix.mul_assoc]
    exact compressed_mul_inv o q a g ha
  · intro g P
    by_cases h : P = M g * L g
    · refine ⟨L g, h, ?_⟩
      intro _ v hv b
      have z (i : Aperture p B q a) : Sᵀ v i = 0 := by
        have : i.val ≠ v.val := by
          intro e
          rw [← e] at hv
          exact hv.not_ge i.property
        simp only [S, transpose_apply, testProj, of_apply, ite_eq_right this]
      simp only [L, Matrix.mul_apply, z, zero_mul, Finset.sum_const_zero]
    · refine ⟨(o.pointMat q g)⁻¹ * P, ?_, fun he => (h he).elim⟩
      rw [← Matrix.mul_assoc, (triangular o q g).mul_inv, Matrix.one_mul]
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Interpolation
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit
open OAI.NumberTheory.ABC MvPolynomial Witt
open OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Decoder (G weight_option option_degree_coarse)
variable {p d s : ℕ} {B : Shape d s} [Fact p.Prime] [NeZero d] [NeZero s] (o : Orbit p B)
private theorem linear_form_mem {ι σ R : Type*} [Fintype ι] [CommSemiring R]
    (f : ι → MvPolynomial σ R) (ψ : MvPolynomial σ R →ₗ[R] R)
    (B : Submodule R (ι → R))
    (h : ∀ n, ψ (monomial n 1) ≠ 0 → (fun i => (f i).coeff n) ∈ B) :
    (fun i => ψ (f i)) ∈ B := by
  classical
  let S := Finset.univ.biUnion fun i => (f i).support
  have hf i : f i = ∑ n ∈ S, (f i).coeff n • monomial n (1 : R) := by
    simp only [← map_smul, smul_eq_mul, mul_one]
    refine (as_sum (f i)).trans (Finset.sum_subset ?_ ?_)
    · intro n hn
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hn⟩
    · intro n _ hn
      rw [notMem_support_iff.mp hn, map_zero]
  have he : (fun i => ψ (f i)) =
      ∑ n ∈ S, ψ (monomial n 1) • (fun i => (f i).coeff n) := by
    funext i
    calc
      _ = ψ (∑ n ∈ S, (f i).coeff n • monomial n 1) := congrArg ψ (hf i)
      _ = _ := by simp [Finset.sum_apply, mul_comm]
  rw [he]
  refine B.sum_mem fun n _ => ?_
  by_cases hz : ψ (monomial n 1) = 0
  · rw [hz, zero_smul]; exact B.zero_mem
  · exact B.smul_mem _ (h _ hz)
private theorem change_mem (q : ℕ) (a : ℝ) (g : Reduct d s p)
    (change : Slot B → MvPolynomial (Option (Slot B)) (ZMod p))
    (hc : ∀ v, Low (fun i => Option.elim i 1 (smallWt p)) (smallWt p v) (change v))
    (m : Option (Slot B) →₀ ℕ)
    (hm : Finsupp.weight (fun i => Option.elim i 1 (smallWt p)) m ≤
      a * q * (p : ℝ)^(s-1)) :
    (fun v : Ambient p B q =>
      (aeval change (aeval (o.point g) (monomial v.val (1 : ZMod p)))).coeff m)
      ∈ o.packetSpan q a g := by
  refine linear_form_mem (fun v : Ambient p B q =>
    aeval (o.point g) (monomial v.val (1 : ZMod p)))
    ((lcoeff (ZMod p) m).comp (aeval change).toLinearMap) (o.packetSpan q a g) ?_
  intro n hn
  have low : Low (smallWt p) (Finsupp.weight (smallWt p) n)
      (monomial n (1 : ZMod p)) := Low.monomial le_rfl
  exact o.gen_mem q a g n (((low.aeval hc) m (mem_support_iff.mpr hn)).trans hm)
variable (q : ℕ) (a σ : ℝ) (g : G d (Polynomial (OAI.NumberTheory.ABC.Witt.W p s (ZMod p))))
  (D : ℕ) (t : OAI.NumberTheory.ABC.Witt.W p s (ZMod p))
private def Interpolates (z : Ambient p B q → ZMod p) : Prop :=
  ∃ w : Ambient p B q → Polynomial (ZMod p),
    (∀ v, (w v).natDegree ≤ D * (4 * d^2 * q)) ∧
    (∀ v, (w v).eval (W.base t) = z v) ∧
    ∀ (x : OAI.NumberTheory.ABC.Witt.W p s (ZMod p)) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
      (fun v => (Polynomial.taylor (W.base x) (w v)).coeff h)
      ∈ o.packetSpan q (a + σ) (Unitriangular.map (Polynomial.evalRingHom x) g)
private theorem gen_interpolates (hg : Horizontal B g D) (m : Aperture p B q a) :
    o.Interpolates q a σ g D t (o.gen q (Unitriangular.map (Polynomial.evalRingHom t) g) m.val) := by
  obtain ⟨path, hd, ht, hx⟩ := o.curve g D hg t
  let M (v : Ambient p B q) := monomial v.val (1 : ZMod p)
  let f (v : Ambient p B q) : Polynomial (ZMod p) :=
    (optionEquivRight _ _ (aeval path (M v))).coeff m.val
  have hP : 0 < p^(s-1) := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨fun v => Decoder.Cartier.lower (p^(s-1)) (W.base t) (f v), ?_, ?_, ?_⟩
  · intro v
    apply Decoder.Cartier.natDegree_lower_le hP
    have hMv : Deg (carnot p) ((4*d^2*q*p^(s-1) : ℕ) : ℝ) (M v) := by
      push_cast
      exact Deg.monomial v.property
    refine option_degree_coarse (fun i => zero_le_one.trans (one_le_carnot p i)) ?_ _
    exact ((hMv.scaled (Nat.cast_nonneg D)).aeval hd).mono (by push_cast; exact le_of_eq (by ring))
  · intro v
    obtain ⟨t0, ht0⟩ := ZMod.intCast_surjective (W.base t)
    rw [← ht0, Decoder.Cartier.eval_lower, ht0]
    unfold f
    rw [Decoder.optionEquivRight_eval_coeff, ← AlgHom.comp_apply, comp_aeval,
      show (fun v => aeval (fun j => Option.elim j (C (W.base t)) X) (path v)) = _
        from funext ht]
    rfl
  · intro x h hh
    obtain ⟨x0, hx0⟩ := ZMod.intCast_surjective (W.base x)
    rw [← hx0]
    apply Decoder.Cartier.taylor_coeff_lower_mem
    intro e0 hd
    rw [hx0]
    obtain ⟨change, hc, he⟩ := hx x
    simp only [f, Decoder.optionEquivRight_taylor_coeff, Decoder.optionEquivRight_coeff_coeff]
    have he' (u : MvPolynomial (Slot B) (ZMod p)) :
        aeval (fun j => Option.elim j (C (W.base x) + X none) (fun v => X (some v)))
            (aeval path u) =
          aeval change (aeval (o.point (Unitriangular.map (Polynomial.evalRingHom x) g)) u) := by
      simp only [← AlgHom.comp_apply, comp_aeval, he]
    simp only [he']
    refine o.change_mem q _ _ change hc _ ?_
    rw [weight_option, add_mul, add_mul, add_comm (_ * _ * _)]
    apply add_le_add _ m.property
    calc
      (e0 : ℝ) ≤ ((h : ℝ) + 1) * (p : ℝ)^(s-1) := by exact_mod_cast hd.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
theorem packetSpan_interpolate (hg : Horizontal B g D) (z : Ambient p B q → ZMod p)
    (hz : z ∈ o.packetSpan q a (Unitriangular.map (Polynomial.evalRingHom t) g)) :
    ∃ w : Ambient p B q → Polynomial (ZMod p),
      (∀ v, (w v).natDegree ≤ D * (4 * d^2 * q)) ∧
      (∀ v, (w v).eval (W.base t) = z v) ∧
      ∀ (x : OAI.NumberTheory.ABC.Witt.W p s (ZMod p)) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
        (fun v => (Polynomial.taylor (W.base x) (w v)).coeff h)
        ∈ o.packetSpan q (a + σ) (Unitriangular.map (Polynomial.evalRingHom x) g) := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    exact o.gen_interpolates q a σ g D t hg m
  | zero =>
    refine ⟨fun _ => 0, by simp, by simp, fun x h _ => ?_⟩
    simp only [map_zero, Polynomial.coeff_zero]
    exact Submodule.zero_mem _
  | add y y' _ _ ih ih' =>
    obtain ⟨w, hd, he, hw⟩ := ih
    obtain ⟨w', hd', he', hw'⟩ := ih'
    refine ⟨fun v => w v + w' v, fun v => ?_, by simp [he, he'], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (hd v) (hd' v))
    · simp only [map_add, Polynomial.coeff_add]
      exact Submodule.add_mem _ (hw x h hh) (hw' x h hh)
  | smul r y _ ih =>
    obtain ⟨w, hd, he, hw⟩ := ih
    refine ⟨fun v => r • w v, fun v => ?_, by simp [Polynomial.eval_smul, he], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_smul_le _ _).trans (hd v)
    · simp only [map_smul, Polynomial.coeff_smul]
      exact Submodule.smul_mem _ r (hw x h hh)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Realization
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
theorem frame_realize {d s p : ℕ} [Fact p.Prime] [NeZero d] [NeZero s]
    {B : Shape d s} (o : Orbit p B) (q : ℕ) (a : ℝ) (hq : d^3 ≤ q)
    (ha : 0 < a) (ha' : a ≤ 1/4) :
    ∃ fr : FrameData o q a, Supports B fr.packet a q := by
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  obtain ⟨fr⟩ := o.exists_frameData q a ha.le ha1
  refine ⟨fr, {
    dim := Ambient.dim p ha ha1 hq
    pop := Ambient.pop p
    curve := ?_
  }⟩
  intro σ hσ hσ' hq'
  refine ⟨o.packetSpan q (a + σ), ?_, ?_, ?_⟩
  · intro g
    change LinearMap.range (fr.frame g).mulVecLin ≤ _
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    exact o.packetSpan_mono q g (le_add_of_nonneg_right hσ.le)
      (o.frame_col_mem q a g fr b)
  · intro g
    exact (Nat.cast_le.mpr (o.finrank_packetSpan_le q (a + σ) g)).trans
      (Aperture.grow p ha hσ hσ' hq')
  · intro g D hg t b
    exact o.packetSpan_interpolate q a σ g D t hg _ (o.frame_col_mem q a _ fr b)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.ProbeIdentities
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC.Decoder (inflate testMonomial joint inBlocks inflate_correct)
open OAI.NumberTheory.ABC.Decoder
  (weight_eq_sum_curry curry_joinAddEquiv joinAddEquiv_curry weight_joinAddEquiv)
open OAI.NumberTheory.ABC Witt Finsupp MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker
variable {d s p q n : ℕ} {B : Shape d s} {a : ℝ}
def channelWt (p : ℕ) (i : Fin n) (x : Fin n × Slot B) : ℝ :=
  if x.1 = i then carnot p x.2 else 0
theorem weight_channelWt (i : Fin n) (m : (Fin n × Slot B) →₀ ℕ) :
    weight (channelWt p i) m = weight (carnot p) (m.curry i) := by
  rw [weight_eq_sum_curry, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [channelWt]
  · intro j _ hj
    simp [channelWt, hj, weight_apply]
private theorem test_deg (ha : a ≤ 1) (b : Fin n → Aperture p B q a) (i : Fin n) :
    Deg (channelWt p i) ((d : ℝ)^2 * q * (p : ℝ)^(s-1))
      (testMonomial (k := ZMod p) Subtype.val (Aperture.embed ha) b) := by
  apply Deg.monomial
  rw [weight_channelWt, joint, curry_joinAddEquiv]
  exact (b i).carnot_le ha
private theorem support_tested (ha : a ≤ 1) (b : Fin n → Aperture p B q a)
    {f : MvPolynomial (Fin n × Slot B) (ZMod p)}
    (hf : ∀ i, Deg (channelWt p i) ((d : ℝ)^2 * q * (p : ℝ)^(s-1)) f) :
    ∀ m ∈ (testMonomial Subtype.val (Aperture.embed ha) b * f).support,
      m ∈ Set.range (joint (Subtype.val : Ambient p B q → _)) := by
  intro m hm
  refine ⟨fun i => ⟨m.curry i, ?_⟩, joinAddEquiv_curry _⟩
  rw [← weight_channelWt i m]
  refine ((test_deg ha b i).mul (hf i) m hm).trans ?_
  rw [← two_mul, ← mul_assoc, ← mul_assoc]
  gcongr
  norm_num
private theorem joint_budget (ha : 0 ≤ a) {β : ℝ}
    (J : Finset (Fin n)) (hJ : (J.card : ℝ) ≤ β * n)
    (v : Fin n → Ambient p B q)
    (hv : ∀ j ∉ J, weight (smallWt p) (v j).val ≤ a * q * (p : ℝ)^(s-1)) :
    weight (fun x => smallWt p x.2) (joint Subtype.val v) ≤
      (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ)^(s-1) := by
  let aperture := a * q * (p : ℝ)^(s-1)
  let cutoff := 4 * (d : ℝ)^2 * q * (p : ℝ)^(s-1)
  have ha' : 0 ≤ aperture := by dsimp [aperture]; positivity
  rw [joint, weight_joinAddEquiv]
  calc
    _ ≤ ∑ j, (aperture + if j ∈ J then cutoff else 0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split
      · exact (weight_smallWt_le p (v j).val).trans
          ((v j).property.trans (le_add_of_nonneg_left ha'))
      · rw [add_zero]
        exact hv j ‹_›
    _ = n * aperture + J.card * cutoff := by
      simp [Finset.sum_add_distrib]
    _ ≤ n * aperture + β * n * cutoff := by
      have : 0 ≤ cutoff := by dsimp [cutoff]; positivity
      gcongr
    _ = _ := by dsimp [aperture, cutoff]; ring
variable [Fact p.Prime] [NeZero d] [NeZero s] {o : Orbit p B}
variable {Row Col : Type*} [Fintype Row] {β radius : ℝ}
def Residual (q : ℕ) (o : Orbit p B) (g : Fin n → Reduct d s p) (radius : ℝ)
    (f : MvPolynomial (Fin n × Slot B) (ZMod p)) : Prop :=
  (∀ i, Deg (channelWt p i) ((d : ℝ)^2 * q * (p : ℝ)^(s-1)) f) ∧
  High (fun x => smallWt p x.2) radius
    (inBlocks (fun j => o.point (g j)) f)
theorem readJets (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hr : (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ)^(s-1) ≤ radius)
    (g : Fin n → Reduct d s p)
    (F : Matrix Col Row (MvPolynomial (Fin n × Slot B) (ZMod p)))
    (S : Matrix Row Col (ZMod p)) (target : Matrix Col Col (ZMod p))
    (P : Fin n → Matrix (Ambient p B q) (Aperture p B q a) (ZMod p))
    (J : Finset (Fin n)) (hJ : (J.card : ℝ) ≤ β * n)
    (hP : ∀ j ∉ J, P j = fr.frame (g j))
    (h : ∀ e0 e0', Residual q o g radius
      ((F * S.map (C (σ := Fin n × Slot B))) e0 e0' - C (target e0 e0'))) :
    inflate Subtype.val (Aperture.embed (p := p) (B := B) (q := q) ha') F * (piKronecker P ⊗ₖ S) =
      piKronecker (fun j => testProj p B q a * P j) ⊗ₖ target := by
  choose Q hQ hgood using fun j => fr.liftAmbient (g j) (P j)
  refine inflate_correct Subtype.val_injective _ _ (testProj_apply ha')
    (fun j => o.point (g j)) F S target P Q ?_ ?_
  · exact hQ
  intro b e0 e0'
  refine ⟨support_tested ha' b (h e0 e0').1, ?_⟩
  intro v c nz
  rw [piKronecker_apply, Finset.prod_ne_zero_iff] at nz
  rw [map_mul]
  apply ((h e0 e0').2.mul_left (fun x => smallWt_nonneg ..)).coeff_eq_zero
  refine (joint_budget ha J hJ v ?_).trans hr
  intro j hj
  exact le_of_not_gt fun hx =>
    nz j (Finset.mem_univ j) (hgood j (hP j hj) (v j) hx (c j))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Polarization
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC.Decoder (central inBlocks inBlocks_rename)
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Polar
variable {d n p s q : ℕ} {B : Shape d s} [Fact p.Prime]
private def combine (θ : Fin n → (W p s (MvPolynomial (Slot B) (ZMod p)))) (i : Fin n) : W p s (MvPolynomial (Fin n × Slot B) (ZMod p)) :=
  W.map (rename (Prod.mk i)) (θ i)
private theorem combine_deg (θ : Fin n → (W p s (MvPolynomial (Slot B) (ZMod p)))) (hθ : ∀ i, WDeg (carnot p) d (θ i))
    (f : WP (Fin n) s (ZMod p)) (i : Fin n) {e0 : ℝ}
    (hf : Deg (fun x => if x.1 = i then wt p x else 0) e0 f) :
    Deg (channelWt p i) (d * e0) (waeval (combine θ) f) := by
  refine (hf.scaled (Nat.cast_nonneg d)).aeval ?_
  rintro ⟨j, r⟩
  simp only [combine, W.slot_map, Pi.smul_apply, smul_eq_mul]
  split
  next h =>
    subst i
    exact (hθ j r).rename (by simp [channelWt])
  next h =>
    have hx := (hθ j r).scaled (show (0 : ℝ) ≤ 0 from le_rfl)
    rw [zero_mul] at hx
    rw [mul_zero]
    exact hx.rename (by simp [channelWt, h])
private theorem combine_subst (θ : Fin n → (W p s (MvPolynomial (Slot B) (ZMod p))))
    (c : Fin n → Slot B → MvPolynomial (Slot B) (ZMod p)) (i : Fin n) :
    W.map (inBlocks c) (combine θ i) =
      combine (fun j => W.map (aeval (c j)) (θ j)) i := by
  apply W.ext; intro r
  simp only [combine, W.slot_map, inBlocks_rename]
variable [NeZero d] [NeZero s]
private theorem combine_high (o : Orbit p B) (g : Fin n → Reduct d s p)
    (θ : Fin n → (W p s (MvPolynomial (Slot B) (ZMod p)))) (y : Fin n → W p s (ZMod p))
    (hθ : ∀ i, W.map (aeval (o.point (g i))) (θ i) = W.map C (y i) + centerVar p B)
    (f : WP (Fin n) s (ZMod p)) {r : ℝ}
    (hf : Jet y r f 0) :
    High (fun x => smallWt p x.2) r
      (inBlocks (fun i => o.point (g i)) (waeval (combine θ) f)) := by
  let center := combine (fun _ : Fin n => centerVar p B)
  have eq : inBlocks (fun i => o.point (g i)) (waeval (combine θ) f) =
      waeval center (shift y f) := by
    rw [algHom_waeval, waeval_shift]
    apply waeval_congr
    intro i
    rw [combine_subst]
    simp only [center, combine, hθ, map_add]
    congr 1
    apply W.ext; intro j
    simp only [W.slot_map, rename_C, MvPolynomial.algebraMap_eq]
  rw [eq]
  rw [Jet, sub_zero] at hf
  refine hf.aeval ?_
  rintro ⟨i, j⟩
  simp only [center, combine, W.slot_map, centerVar, rename_X]
  exact Low.X le_rfl
variable {σ : Type} [Fintype σ] {D : ℝ}
theorem exists_transfer
    (o : Orbit p B) (mask : Fin n → Reduct d s p)
    (A : Fin n → σ → ℤ) (pol : Polarization A p s D (s * q * (p : ℝ)^(s-1))) :
    ∃ T : WP σ s (ZMod p) →ₗ[ZMod p] (MvPolynomial (Fin n × Slot B) (ZMod p)), T 1 = 1 ∧
      ∀ (z : σ → W p s (ZMod p)) (r : ℝ) (f),
        Deg (wt p) D f →
        Jet z r f 0 →
        Residual q o
          (fun i => mask i * central d (∑ x, (A i x : W p s (ZMod p)) * z x)) r (T f) := by
  choose θ hdeg hcenter using fun i => o.center (mask i)
  refine ⟨(waeval (combine θ)).toLinearMap.comp pol.T, by simp [pol.one], ?_⟩
  intro z r f hD hf
  change Residual _ _ _ _ (waeval (combine θ) (pol.T f))
  constructor
  · intro i
    refine (combine_deg θ hdeg (pol.T f) i (pol.deg f i)).mono ?_
    rw [← mul_assoc, ← mul_assoc, pow_two]
    gcongr
    exact B.le
  · refine combine_high _ _ θ (fun i => ∑ x, (A i x : W p s (ZMod p)) * z x)
      (fun i => hcenter i _) _ ?_
    simpa using (pol.jet hD Deg.zero hf)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Decoding
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC (HasCert)
open OAI.NumberTheory.ABC.Decoder (central HasDecode inflate)
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Polar OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker
variable {Row Col : Type} [Fintype Row]
section
open OAI.NumberTheory.ABC
variable {α β k : Type} [CommRing k]
  {T : MvPolynomial α k →ₗ[k] MvPolynomial β k}

private theorem transfer_C (hT : T 1 = 1) (c : k) : T (C c) = C c := by
  have : C c = c • (1 : MvPolynomial α k) := by
    rw [Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]
  rw [this, map_smul, hT, Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]

private theorem transfer_mul_C (f : MvPolynomial α k) (c : k) :
    T (f * C c) = T f * C c := by
  simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_comm (C c)] using map_smul T c f

private theorem transfer_entry (hT : T 1 = 1)
    (F : Matrix Col Row (MvPolynomial α k)) (S : Matrix Row Col k) (d e : Col) (t : k) :
    T ((F * S.map (C (σ := α))) d e - C t) =
      (F.map T * S.map (C (σ := β))) d e - C t := by
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sub, transfer_C hT, map_sum, transfer_mul_C]

private theorem deg_entry {w : α → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (F : Matrix Col Row (MvPolynomial α k)) (hF : ∀ d r, Deg w D (F d r))
    (S : Matrix Row Col k) (d e : Col) (t : k) :
    Deg w D ((F * S.map (C (σ := α))) d e - C t) := by
  rw [Matrix.mul_apply]
  refine Deg.sub (Deg.sum fun r _ => ?_) (Deg.C hD)
  rw [Matrix.map_apply, mul_comm]
  exact (hF d r).C_mul _

private theorem sub_probe (F : Matrix Col Row (MvPolynomial α k)) (S S' : Matrix Row Col k) :
    F * (S - S').map (C (σ := α)) =
      F * S.map (C (σ := α)) - F * S'.map (C (σ := α)) := by
  rw [← Matrix.mul_sub]
  congr 1
  ext; simp
end
variable {d s p n q : ℕ} {B : Shape d s} [NeZero d] [NeZero s] [Fact p.Prime]
variable {σ L Alt : Type} [Fintype σ] [DecidableEq Col]
variable {A : Fin n → σ → ℤ} {z : L → σ → W p s (ZMod p)}
  {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
  {D degree radius β a : ℝ}
private def Reads (q : ℕ) (o : Orbit p B) (g : Fin n → Reduct d s p) (radius : ℝ)
    (F : Matrix Col Row (MvPolynomial (Fin n × Slot B) (ZMod p))) (U : Matrix Row Col (ZMod p)) (Y : Matrix Col Col (ZMod p)) : Prop :=
  ∀ e0 e, Residual q o g radius
    ((F * U.map (C (σ := Fin n × Slot B))) e0 e - C (Y e0 e))
private def centers (A : Fin n → σ → ℤ) (z : L → σ → W p s (ZMod p))
    (mask : Fin n → Reduct d s p) (i : L) (j : Fin n) : Reduct d s p :=
  mask j * central d (∑ x, (A j x : W p s (ZMod p)) * z i x)
private theorem reads_certificate
    (pol : Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)))
    (hD : 0 ≤ D) (hd : degree ≤ D) (target : L)
    (hcert : HasCert z S first target degree radius)
    (o : Orbit p B) (mask : Fin n → Reduct d s p) :
    ∃ F : Matrix Col Row (MvPolynomial (Fin n × Slot B) (ZMod p)),
      (∀ i alt, Reads q o (centers A z mask i) radius F (S i first - S i alt) 0) ∧
      Reads q o (centers A z mask target) radius F (S target first) 1 := by
  obtain ⟨T, hT, ht⟩ := exists_transfer o mask A pol
  obtain ⟨F, hdeg, hdiff, hid⟩ := hcert
  have hdeg' := fun e0 r => (hdeg e0 r).mono hd
  refine ⟨F.map T, ?_, ?_⟩
  · intro i alt e0 e
    rw [← transfer_entry hT]
    refine ht (z i) _ _ (deg_entry hD F hdeg' _ _ _ _) ?_
    rw [Matrix.zero_apply, map_zero, sub_zero, sub_probe, Matrix.sub_apply,
      Jet, sub_zero]
    exact hdiff i alt e0 e
  · intro e0 e
    rw [← transfer_entry hT]
    refine ht (z target) _ _ (deg_entry hD F hdeg' _ _ _ _) ?_
    simpa only [Jet, sub_zero, Matrix.one_apply, apply_ite C, map_zero, map_one] using hid e0 e
variable {o : Orbit p B}
private theorem hasDecode_frame
    (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (pol : Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)))
    (hcert : ∀ target, HasCert z S first target degree radius)
    (hD : 0 ≤ D) (hd : degree ≤ D)
    (hr : (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius) :
    HasDecode β S first (testProj p B q a)
      (fun i j mask => fr.frame (mask * central d (∑ x, (A j x : W p s (ZMod p)) * z i x))) := by
  intro target mask
  obtain ⟨F, hdiff, hid⟩ := reads_certificate pol hD hd target (hcert target) o mask
  refine ⟨inflate Subtype.val (Aperture.embed ha') F, ?_⟩
  intro i P J hJ hP
  constructor
  · intro alt
    rw [readJets fr ha ha' hr (centers A z mask i) F _ 0 P J hJ hP (hdiff i alt)]
    simp
  · rintro rfl
    exact readJets fr ha ha' hr _ F _ _ P J hJ hP hid
theorem FrameData.robust
    (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Robust fr.packet a q := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pol hcert hD hd _ hr
  exact hasDecode_frame fr ha ha' pol hcert hD hd hr
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Existence
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Filter
theorem robustPacketExistence : RobustPacketExistence := by
  intro d s _ _ B _ a ha ha'
  filter_upwards [eventually_ge_atTop (d^3)] with q hq
  have h (p : ℕ) [Fact p.Prime] :
      ∃ P : OAI.NumberTheory.ABC.Decoder.Packet (Reduct d s p) p, Supports B P a q ∧ Robust P a q := by
    obtain ⟨o⟩ := NormalForm.nonempty_orbit p B
    obtain ⟨fr, hfr⟩ := frame_realize o q a hq ha ha'
    exact ⟨_, hfr, fr.robust ha.le (ha'.trans (by norm_num))⟩
  exact ⟨fun p _ => (h p).choose, fun p _ => (h p).choose_spec.1, fun p _ => (h p).choose_spec.2⟩
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Endpoint
noncomputable section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open NumberField Filter
open Fintype (card)
open Real (exp log)
structure Data (K : Type) [Field K] [NumberField K]
    (σ : Scale) extends ProbeData K σ where
  D : Type
  Minus : Type
  Plus : Type
  [finD : Fintype D]
  [decD : DecidableEq D]
  [inhD : Nonempty D]
  [finMinus : Fintype Minus]
  [decMinus : DecidableEq Minus]
  [inhMinus : Nonempty Minus]
  [finPlus : Fintype Plus]
  [decPlus : DecidableEq Plus]
  [inhPlus : Nonempty Plus]
  minus : D → Minus
  plus : D → Plus
  even_minus : Transport.EvenFibers minus
  even_plus : Transport.EvenFibers plus
  size_minus : log (card Minus) ≤ σ.B
  size_plus : log (card Plus) ≤ σ.cmask * σ.B
  R : Fin σ.N → Fin σ.n → Matrix D D (𝓞 K)
  det_ne (i j) : (R i j).det ≠ 0
  small (i j y x) (v : InfinitePlace K) : v (R i j y x) ≤ exp (σ.zeta * h i / (4 * σ.n))
namespace Data
instance supply269__finD {K : Type} [Field K] [NumberField K] {σ : Scale} (X : Data K σ) : Fintype X.D := X.finD
instance supply269__decD {K : Type} [Field K] [NumberField K] {σ : Scale} (X : Data K σ) : DecidableEq X.D := X.decD
instance supply269__inhD {K : Type} [Field K] [NumberField K] {σ : Scale} (X : Data K σ) : Nonempty X.D := X.inhD
instance supply269__finMinus {K : Type} [Field K] [NumberField K] {σ : Scale} (X : Data K σ) : Fintype X.Minus := X.finMinus
instance supply269__decMinus {K : Type} [Field K] [NumberField K] {σ : Scale} (X : Data K σ) : DecidableEq X.Minus := X.decMinus
instance supply269__inhMinus {K : Type} [Field K] [NumberField K] {σ : Scale} (X : Data K σ) : Nonempty X.Minus := X.inhMinus
instance supply269__finPlus {K : Type} [Field K] [NumberField K] {σ : Scale} (X : Data K σ) : Fintype X.Plus := X.finPlus
instance supply269__decPlus {K : Type} [Field K] [NumberField K] {σ : Scale} (X : Data K σ) : DecidableEq X.Plus := X.decPlus
instance supply269__inhPlus {K : Type} [Field K] [NumberField K] {σ : Scale} (X : Data K σ) : Nonempty X.Plus := X.inhPlus
variable {K : Type} [Field K] [NumberField K] {σ : Scale}
structure Residue (d : Data K σ) (p : ℕ) [Fact p.Prime] where
  red : 𝓞 K →+* ZMod p
  V : Type
  B : Type
  [finV : Fintype V]
  [finB : Fintype B]
  [decV : DecidableEq V]
  [decB : DecidableEq B]
  [inhV : Nonempty V]
  [inhB : Nonempty B]
  aspect : log (card V) ≤ σ.S ^ 5 + log (card B)
  π : Matrix B V (ZMod p)
  Fminus : d.Minus → Matrix V B (ZMod p)
  Fplus : Fin σ.N → Fin σ.n → d.Plus → Matrix V B (ZMod p)
  proj_minus (a) : π * Fminus a = 1
  proj_plus (i j b) : π * Fplus i j b = 1
  split : HasSplit σ.lam σ.kappa σ.B (fun i j =>
    Transport.discrepancy (Fminus ∘ d.minus) (Fplus i j ∘ d.plus)
      ((d.R i j).map red))
  decode : Decoder.HasDecode σ.beta (fun i a => (d.probe i a).map red) d.first π Fplus
instance supply269_Residue_finV {d : Data K σ} {p : ℕ} [Fact p.Prime] (X : d.Residue p) : Fintype X.V := X.finV
instance supply269_Residue_finB {d : Data K σ} {p : ℕ} [Fact p.Prime] (X : d.Residue p) : Fintype X.B := X.finB
instance supply269_Residue_decV {d : Data K σ} {p : ℕ} [Fact p.Prime] (X : d.Residue p) : DecidableEq X.V := X.decV
instance supply269_Residue_decB {d : Data K σ} {p : ℕ} [Fact p.Prime] (X : d.Residue p) : DecidableEq X.B := X.decB
instance supply269_Residue_inhV {d : Data K σ} {p : ℕ} [Fact p.Prime] (X : d.Residue p) : Nonempty X.V := X.inhV
instance supply269_Residue_inhB {d : Data K σ} {p : ℕ} [Fact p.Prime] (X : d.Residue p) : Nonempty X.B := X.inhB
variable (d : Data K σ)
def Decodable : Prop :=
  ∃ e : ℕ, ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (r : d.Residue p), card r.V ≤ p ^ e
def Tall (h₀ : ℝ) : Prop :=
  ∀ i, h₀ * (1 + log (card d.Row) + log (card d.Col) + log (card d.D)) ≤ d.h i
end Data
def NoTransport : Prop :=
  ∀ σ, ∃ h₀ : ℝ, ∀ (K : Type) [Field K] [NumberField K]
    (d : Data K σ), d.Tall h₀ → ¬d.Decodable
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.StackTensor
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
open OAI.NumberTheory.ABC
open NumberField OAI.NumberTheory.Transcendence.Tensor
open Fintype (card)
open Real (log)
variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
abbrev MinusN := Fin σ.n → d.Minus
abbrev PlusN := Fin σ.n → d.Plus
abbrev DN := Fin σ.n → d.D
abbrev MLeg := Fin σ.N × d.Alt × d.DN × d.Col
abbrev Base := d.MinusN × d.DN × d.MLeg × d.PlusN
abbrev X := d.Base × d.Row
def baseLayout : Layout Plane d.Base :=
  (Layout.atom σ.scene.A _).prod
    ((Layout.atom σ.scene.L _).prod
      ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _)))
def layout : Layout Plane d.X :=
  d.baseLayout.prod (.atom σ.scene.T _)
abbrev Blocks := Fin σ.N → d.Alt → Matrix d.Row d.Col (𝓞 K)
def stack (z : d.Blocks) : d.X → 𝓞 K :=
  fun ((a, x, (i, l, y, c), b), r) =>
    if a = d.minus ∘ x ∧ b = d.plus ∘ y then
      (∏ j, d.R i j (y j) (x j)) * z i l r c
    else 0
def old (j : ℕ) : d.Blocks :=
  fun i l => if i.val < j then d.probe i d.first - d.probe i l else 0
def spike (target : Fin σ.N) (z : Matrix d.Row d.Col (𝓞 K)) : d.Blocks :=
  fun i l => if i = target ∧ l = d.first then z else 0
def U (j : ℕ) : d.X → 𝓞 K :=
  d.stack (d.old j)
def C (target : Fin σ.N) : d.X → 𝓞 K :=
  d.stack (d.spike target (d.probe target d.first))
def P : ℝ :=
  dist σ.scene.A σ.scene.L * log (card d.MinusN) +
  dist σ.scene.L σ.scene.M * log (card d.DN) +
  dist σ.scene.M σ.scene.T * log (card d.PlusN) +
  dist σ.scene.M σ.scene.T * log (card d.Row)
lemma map_stack_apply {A : Type} [CommRing A] (f : 𝓞 K →+* A)
    (z : d.Blocks) (a x i l y c b r) :
    (f ∘ d.stack z) ((a, x, (i, l, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, f (d.R i j (y j) (x j))) * f (z i l r c)
      else 0 := by
  simp only [Function.comp_apply, stack, apply_ite f, map_mul, map_prod, map_zero]
def skeleton : Cost.Data K σ :=
  { d with
    toLooseProbeData := d.toProbeData.toLooseProbeData
    R := fun _ _ => 1
    det_ne := by simp
    small := by
      intro i j y x
      have := d.h_pos i
      have := σ.zeta_pos
      have hl : |((1 : Matrix d.D d.D ℤ) y x : ℝ)| ≤ 1 := by
        rw [Matrix.one_apply]
        split <;> simp
      exact hl.trans (Real.one_le_exp (by positivity)) }
lemma layout_supp : d.layout.supp ⊆ σ.scene.sites :=
  d.skeleton.layout_supp
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.DistinguishedTerm
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
open OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Cost hiding Data
open OAI.NumberTheory.ABC.Cost.MarkedBound (diff_abv size_bound)
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith NumberField
open Real (exp log)
open Data
section
variable {σ : OAI.NumberTheory.ABC.Scale} {K : Type} [Field K] [NumberField K] (d : Data K σ)
def distinguished (i : Fin σ.N) (a : d.Alt) : d.X → K :=
  (algebraMap (𝓞 K) K) ∘ d.stack (d.spike i (d.probe i a))
lemma price_difference (i : Fin σ.N) (a : d.Alt)
    (H : ColdPrice K) (m : ℕ) :
    H.val (wave d.layout σ.scene.M m)
        (markedTensor m ((algebraMap (𝓞 K) K) ∘ d.U i.val) (distinguished d i d.first - distinguished d i a)) ≤
      ↑((m : ℝ) * H.real d.layout ((algebraMap (𝓞 K) K) ∘ d.U (i.val + 1))) := by
  let tag (b : Bool) (j : Fin σ.N) (l : d.Alt) : d.Alt :=
    if b then
      if j = i ∧ l = d.first then a else d.first
    else if j.val < i.val then l else d.first
  have old_tag (j : Fin σ.N) (l : d.Alt) :
      d.old (i.val + 1) j (tag false j l) = d.old i.val j l := by
    simp only [old, tag, Bool.false_eq_true, ↓reduceIte]
    by_cases hj : j.val < i.val
    · rw [ite_eq_left (Nat.lt_succ_of_lt hj), ite_eq_left hj, ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right hj, sub_self, ite_self]
  have new_tag (j : Fin σ.N) (l : d.Alt) :
      d.old (i.val + 1) j (tag true j l) =
        d.spike i (d.probe i d.first) j l - d.spike i (d.probe i a) j l := by
    by_cases h : j = i ∧ l = d.first
    · rcases h with ⟨rfl, rfl⟩
      simp [old, spike, tag]
    · simp [old, spike, tag, h]
  apply markedTensor_price_le (f := fun
    (b, ((α, x, (j, l, y, c), δ), r)) ↦ ((α, x, (j, tag b j l, y, c), δ), r))
  ·
    rintro s ⟨b, ⟨_, _, m₁, _⟩, _⟩ ⟨b', ⟨_, _, m₂, _⟩, _⟩
      ⟨hb, ⟨hα, hx, hm, hδ⟩, hr⟩
    refine ⟨⟨hα, hx, fun e => ?_, hδ⟩, hr⟩
    obtain rfl : b = b' := hb e
    obtain rfl : m₁ = m₂ := hm e
    rfl
  · rintro ⟨⟨α, x, ⟨j, l, y, c⟩, δ⟩, r⟩
    rw [U, U, map_stack_apply, map_stack_apply, old_tag]
  · rintro ⟨⟨α, x, ⟨j, l, y, c⟩, δ⟩, r⟩
    rw [Pi.sub_apply, distinguished, distinguished, U,
      map_stack_apply, map_stack_apply, map_stack_apply, new_tag]
    split
    · rw [Matrix.sub_apply, map_sub, mul_sub]
    · exact sub_self _
lemma abv_le {x : 𝓞 K} {r : ℝ}
    (v : Place K) (hx : ∀ w : InfinitePlace K, w x ≤ exp r) :
    v.abv x ≤ exp (Gauge.arch v r) := by
  cases v with
  | inf v =>
    rw [Gauge.arch_eq (by simp)]
    exact hx v
  | fin v =>
    have hv : ¬ (Place.fin v).IsInf := by simp
    rw [Gauge.arch_eq_zero hv, Real.exp_zero]
    exact FinPlace.abv_le_one v x
lemma transport_abv (v : Place K) (i : Fin σ.N) (y x : d.DN) :
    v.abv (∏ j, (d.R i j (y j) (x j) : K)) ≤
      exp (Gauge.arch v (σ.zeta * d.h i / 4)) := by
  rw [map_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => v.abv.nonneg _) (fun j _ =>
    abv_le v (d.small i j (y j) (x j)))).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_nat_mul, ← Gauge.arch_const_mul]
  have hn : (σ.n : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ)).mpr σ.n_pos |>.ne'
  congr 2
  field_simp
lemma stack_abv (v : Place K) (z : d.Blocks) (cost : ℝ)
    (h : ∀ i a r c, v.abv ((algebraMap (𝓞 K) K) (z i a r c)) ≤
      exp (cost - Gauge.arch v (σ.zeta * d.h i / 4)))
    (x : d.X) :
    v.abv (((algebraMap (𝓞 K) K) ∘ d.stack z) x) ≤ exp cost := by
  obtain ⟨⟨α, x, ⟨i, a, y, c⟩, δ⟩, r⟩ := x
  rw [map_stack_apply]
  split
  · rw [map_mul]
    refine (mul_le_mul (transport_abv d v i y x) (h i a r c) (v.abv.nonneg _)
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, add_sub_cancel]
  · simpa using (Real.exp_pos cost).le
lemma distinguished_abv (v : Place K) (i : Fin σ.N) (a : d.Alt) (g : ℝ)
    (h : ∀ r c, v.abv (d.probe i a r c : K) ≤ exp g) :
    ∀ x, v.abv (distinguished d i a x) ≤ exp (g + Gauge.arch v (σ.zeta * d.h i / 4)) := by
  apply stack_abv d
  intro j l r c
  rw [spike]
  split
  · rename_i he
    obtain rfl := he.1
    rw [add_sub_cancel_right]
    exact h r c
  · simp only [Matrix.zero_apply, map_zero]
    exact (Real.exp_pos _).le
lemma old_abv (v : Place K) (i : Fin σ.N) (m : ℕ)
    (hm : 1 ≤ m) (hm' : m ≤ σ.mstar) :
    ∀ x, v.abv (((algebraMap (𝓞 K) K) ∘ d.U i.val) x) ≤
      exp (Gauge.arch v (σ.zeta * d.h i / 4 / m)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  apply stack_abv d
  intro j a r c
  rw [old]
  split
  · rename_i hj
    rw [Matrix.sub_apply, map_sub]
    refine (diff_abv d.toProbeData.toLooseProbeData j a v r c).trans ?_
    rw [Real.exp_le_exp, ← Gauge.arch_sub]
    apply Gauge.arch_mono v
    rw [le_sub_iff_add_le, le_div_iff₀ hm0]
    calc
      _ ≤ (4 * d.h j) * m :=
        mul_le_mul_of_nonneg_right (by
          have : σ.zeta * d.h j ≤ 1 * d.h j :=
            mul_le_mul_of_nonneg_right σ.zeta_le_one (d.h_pos j).le
          linarith only [this, d.h_pos j]) hm0.le
      _ ≤ σ.zeta * (σ.separation * d.h j) / 4 := by
        have : 16 * (m : ℝ) ≤ σ.zeta * σ.separation := by
          rw [Scale.separation, mul_add, mul_one, mul_div_cancel₀ _ σ.zeta_pos.ne']
          linarith only [show (m : ℝ) ≤ σ.mstar by exact_mod_cast hm', hm0, σ.zeta_pos]
        linarith only [mul_le_mul_of_nonneg_right this (d.h_pos j).le]
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (d.h_sep j i hj) σ.zeta_pos.le) (by norm_num)
  · simp only [Matrix.zero_apply, map_zero]
    exact (Real.exp_pos _).le
lemma markedTensor_cost (v : Place K) (i : Fin σ.N) (m : ℕ)
    (hm : 1 ≤ m) (hm' : m ≤ σ.mstar)
    (a : d.Alt) (g : ℝ) (h : ∀ r c, v.abv (d.probe i a r c : K) ≤ exp g)
    (x : Fin m × (Fin m → d.X)) :
    v.abv (markedTensor m ((algebraMap (𝓞 K) K) ∘ d.U i.val) (distinguished d i a) x) ≤
      exp (g + Gauge.arch v (σ.zeta * d.h i / 2)) := by
  refine (markedTensor_abv m ?_ (old_abv d v i m hm hm')
    (distinguished_abv d v i a g h) x).trans_eq ?_
  · exact Gauge.arch_nonneg v (by have := σ.zeta_pos; have := d.h_pos i; positivity)
  rw [add_assoc, ← Gauge.arch_const_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne',
    ← Gauge.arch_add]
  congr 3
  ring
lemma price_first (i : Fin σ.N) (H : ColdPrice K) (ht : d.Tall (threshold σ))
    (menu : HeightPrice.Menu H) (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ σ.mstar) :
    H.val (wave d.layout σ.scene.M m)
        (markedTensor m ((algebraMap (𝓞 K) K) ∘ d.U i.val) (distinguished d i d.first)) ≤
      ↑((m : ℝ) * H.real d.layout ((algebraMap (𝓞 K) K) ∘ d.U (i.val + 1)) +
        (Flat.width σ.scene.sites + 1) * 300 / σ.zeta) := by
  obtain ⟨f, light, mean, small⟩ := d.saving i
  have size : 16 + 8 * log (Nat.card (Fin m × (Fin m → d.X))) ≤ σ.zeta * d.h i :=
    size_bound d.skeleton ht i m hm hm'
  refine menu (h := d.h i) σ.scene.sites_nonempty
    (wave_supp m d.layout_supp σ.scene.M_mem)
    σ.zeta_pos σ.zeta_le_one ?_ ?_
    (light.add (Gauge.light_arch (σ.zeta * d.h i / 2))) ?_ ?_ ?_
  · exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))) size
  · rw [le_div_iff₀ (by norm_num), mul_comm]
    exact le_trans (le_add_of_nonneg_left (by norm_num)) size
  · rw [Gauge.mean_add light (Gauge.light_arch _), Gauge.mean_arch]
    linarith only [mean]
  · intro v x
    refine (markedTensor_cost d v i m hm hm' _ _ (d.upper i d.first v) x).trans ?_
    rw [Real.exp_le_exp, ← Gauge.arch_add]
    apply Gauge.arch_mono
    linarith only [d.h_pos i, mul_le_mul_of_nonneg_right σ.zeta_le_one (d.h_pos i).le]
  · intro v
    obtain ⟨a, ha⟩ := small v
    refine ⟨_, price_difference d i a H m, fun x => ?_⟩
    rw [markedTensor_sub, sub_sub_cancel]
    exact markedTensor_cost d v i m hm hm' a (f v) ha x
end
theorem markedTensorBound (σ : OAI.NumberTheory.ABC.Scale) :
    ∃ h₀ : ℝ,
    ∀ {K : Type} [Field K] [NumberField K]
      (d : Data K σ) (H : ColdPrice K),
      d.Tall h₀ → HeightPrice.Menu H →
      H.real d.layout (algebraMap _ K ∘ d.U σ.N) -
        H.real d.layout (algebraMap _ K ∘ d.U 1) ≤ 100 * σ.n * σ.B →
      ∃ i : Fin σ.N, 1 ≤ i.val ∧
        ∀ m : ℕ, 1 ≤ m → m ≤ σ.mstar →
          H.val (wave d.layout σ.scene.M m)
              (markedTensor m (algebraMap _ K ∘ d.U i.val) (algebraMap _ K ∘ d.C i)) ≤
            ↑((m : ℝ) * H.real d.layout (algebraMap _ K ∘ d.U i.val) + markingCost σ) := by
  refine ⟨threshold σ, ?_⟩
  intro K _ _ d H ht menu hf
  obtain ⟨i, hi, hstep⟩ := markedTensor_pigeonhole (N := σ.N) σ.one_le_nB
    (by rw [← mul_assoc]; exact Nat.le_ceil _)
    (fun j => H.real d.layout (algebraMap _ K ∘ d.U j))
    (by rw [← mul_assoc]; exact hf)
  refine ⟨i, hi, fun m hm hm' => (price_first d i H ht menu m hm hm').trans ?_⟩
  rw [WithBot.coe_le_coe, markingCost, ← add_assoc]
  exact add_le_add_left (hstep m (Nat.cast_nonneg _) (by
    rw [← mul_assoc (100 : ℝ)]
    exact (Nat.cast_le.mpr hm').trans σ.mstar_le)) _
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Decodability
noncomputable section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open NumberField OAI.NumberTheory.Transcendence.MatrixApprox
open Fintype (card)
open scoped Kronecker
variable {K : Type} [Field K] [NumberField K] {σ : Scale}
namespace Residue
variable {d : Data K σ} {p : ℕ} [Fact p.Prime] (r : d.Residue p)
lemma card_B_le : card r.B ≤ card r.V := by
  obtain ⟨a⟩ := (inferInstance : Nonempty d.Minus)
  calc
    _ = (r.π * r.Fminus a).rank := by rw [r.proj_minus, Matrix.rank_one]
    _ ≤ r.π.rank := Matrix.rank_mul_le_left _ _
    _ ≤ card r.V := Matrix.rank_le_card_width _
lemma left_inv_first_red (i : Fin σ.N) :
    ∃ B : Matrix d.Col d.Row (ZMod p), B * (d.probe i d.first).map r.red = 1 := by
  obtain ⟨m⟩ := (inferInstance : Nonempty (Fin σ.n → d.Plus))
  obtain ⟨D, hD⟩ := r.decode i m
  have hsmall : ((∅ : Finset (Fin σ.n)).card : ℝ) ≤ σ.beta * σ.n := by
    simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ σ.S := le_trans (by norm_num : (0 : ℝ) ≤ 10 ^ 10) σ.hS
    unfold Scale.beta
    positivity
  have h := (hD i (fun j => r.Fplus i j (m j)) ∅ hsmall (by intros; rfl)).2 rfl
  simp only [r.proj_plus, piKronecker_one, Matrix.one_kronecker_one] at h
  exact leftInverse_of_kronecker h
end Residue
variable (d : Data K σ)
lemma left_inv_first (h : d.Decodable) (i : Fin σ.N) :
    ∃ B : Matrix d.Col d.Row K,
      B * (d.probe i d.first).map (algebraMap (𝓞 K) K) = 1 := by
  obtain ⟨_, hf⟩ := h
  obtain ⟨p, hp, r, -⟩ := hf.exists
  obtain ⟨_, hB⟩ := r.left_inv_first_red i
  exact leftInverse_detect (i := algebraMap (𝓞 K) K)
    (ZMod.ringHom_surjective r.red) Subtype.val_injective hB
lemma left_inv_diff (h : d.Decodable) (i : Fin σ.N) (l : d.Alt) (hl : l ≠ d.first) :
    ∃ B : Matrix d.Col d.Row K,
      B * (d.probe i d.first - d.probe i l).map (algebraMap (𝓞 K) K) = 1 := by
  obtain ⟨B, hB⟩ := d.left_inv_first h i
  rw [Matrix.map_sub]
  case hf => exact map_sub _
  refine leftInverse_sub ?_ hB
  intro r
  simp only [Matrix.map_apply]
  by_cases hz : ∀ c, d.probe i d.first r c = 0
  · exact Or.inl (by simp only [hz, map_zero, implies_true])
  · obtain ⟨c, hc⟩ := not_forall.mp hz
    exact Or.inr (by simp only [d.disjoint i l hl r c hc, map_zero, implies_true])
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.UniformBounds
section

noncomputable section

open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.MatrixApprox

namespace OAI.NumberTheory.ABC.Cost.StackBound

private lemma mirror (s : Scene) :
    Mirror s.A s.L s.M s.T s.flip.L s.flip.M s.L0 s.M0 where
  al := s.dist_flip_AL
  lm := by rw [s.flip.dist_LM, s.dist_LM]
  mt := s.dist_flip_MT
  l_mid := s.mid_L.symm
  m_mid := s.mid_M.symm
  path := by
    rw [s.dist_AT, s.dist_AL0, s.dist_M0T, show dist s.L0 s.M0 = 1 from s.flat.dist_LM]
    ring

set_option maxRecDepth 5000 in
private lemma loss {S : ℝ} (hS : 10 ^ 10 ≤ S) (hS1 : 1 ≤ S)
    (s : Scene) (hs : s = Scene.ofScale S hS1)
    (α D δ : Type) {l n : ℝ} (hn : 0 ≤ n)
    (ha : Real.log (Nat.card α) ≤ n * S ^ 200)
    (hd : Real.log (Nat.card δ) ≤ n * (S ^ 20 * S ^ 200))
    (hl : l ≤ n) :
    2 * (fee s.A s.L s.M s.T α D δ - fee s.A s.L0 s.M0 s.T α D δ +
      dist s.M s.T * l) ≤ 3 * n * S ^ 120 := by
  have ht : s.t = 1 / S ^ 40 := hs ▸ rfl
  have hg : s.g = S ^ 20 := hs ▸ rfl
  have hscale : s.t ^ 2 * (n * S ^ 200) = n * S ^ 120 := by rw [ht]; field_simp
  have hpos : 0 ≤ n * S ^ 200 := mul_nonneg hn (pow_nonneg (zero_le_one.trans hS1) _)
  have hin : (dist s.A s.L - 1) * Real.log (Nat.card α) ≤ n * S ^ 120 / 2 := by
    calc
      _ ≤ (dist s.A s.L - 1) * (n * S ^ 200) :=
        mul_le_mul_of_nonneg_left ha s.al.1
      _ ≤ s.t ^ 2 / 2 * (n * S ^ 200) :=
        mul_le_mul_of_nonneg_right s.al.2 hpos
      _ = n * S ^ 120 / 2 := by rw [← hscale]; ring
  have hout : (dist s.M s.T - s.g) * Real.log (Nat.card δ) ≤ n * S ^ 120 / 2 := by
    calc
      _ ≤ (dist s.M s.T - s.g) * (n * (S ^ 20 * S ^ 200)) :=
        mul_le_mul_of_nonneg_left hd s.mt.1
      _ = (dist s.M s.T - s.g) * s.g * (n * S ^ 200) := by rw [hg]; ring
      _ ≤ s.t ^ 2 / 2 * (n * S ^ 200) :=
        mul_le_mul_of_nonneg_right s.mt' hpos
      _ = n * S ^ 120 / 2 := by rw [← hscale]; ring
  have hdist : dist s.M s.T ≤ S ^ 120 / 2 := by
    have haux : dist s.M s.T - s.g ≤ 1 := by
      calc
        _ ≤ (dist s.M s.T - s.g) * s.g := le_mul_of_one_le_right s.mt.1 s.gone
        _ ≤ s.t ^ 2 / 2 := s.mt'
        _ ≤ 1 := by nlinarith only [s.th.1, s.th.2]
    rw [hg] at haux
    calc
      _ ≤ S ^ 20 + 1 := sub_le_iff_le_add'.mp haux
      _ ≤ S ^ 21 / 2 := by
        linarith only [one_le_pow₀ (n := 20) hS1,
          mul_le_mul_of_nonneg_right (show 4 ≤ S by linarith only [hS])
            (show 0 ≤ S ^ 20 by positivity)]
      _ ≤ S ^ 120 / 2 := by gcongr; norm_num
  rw [fee, fee, s.dist_AL0, s.dist_LM,
    show dist s.L0 s.M0 = 1 from s.flat.dist_LM, s.dist_M0T]
  linarith only [hin, hout, mul_le_mul_of_nonneg_left hl
    (show 0 ≤ dist s.M s.T from dist_nonneg), mul_le_mul_of_nonneg_right hdist hn]

private lemma balanced_pi {I D A : Type} [Finite I] [Fintype D] [Fintype A] [Nonempty D]
    {m : D → A} (hm : Transport.EvenFibers m) : Balanced (fun x : I → D => m ∘ x) := by
  obtain ⟨e, he⟩ := hm.exists_prod
  exact ⟨I → Fin (Fintype.card D / Fintype.card A), inferInstance,
    ⟨fun _ => (e (Classical.arbitrary D)).2⟩,
    (Equiv.piCongrRight (fun _ => e)).trans (.arrowProdEquivProdArrow _ _ _),
    fun _ => funext (fun _ => he _)⟩

private lemma log_card {n : ℕ} {A : Type} [Fintype A] {b : ℝ}
    (h : Real.log (Fintype.card A) ≤ b) :
    Real.log (Nat.card (Fin n → A)) ≤ n * b := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Nat.cast_pow, Real.log_pow]
  gcongr

variable {K : Type} [Field K] [NumberField K] {σ : Scale}

omit [NumberField K] in
private lemma drop_dec {R C : Type} [Fintype R] [DecidableEq C]
    {p : Matrix R C K} (h : ∃ q : Matrix C R K, q * p = 1) :
    HasLeftInv p := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  rw [hq]
  congr
  funext _ _; apply Subsingleton.elim

private lemma bench_eq (d : Data K σ) :
    benchmark σ.scene.A σ.scene.L σ.scene.M σ.scene.T d.MinusN d.DN d.PlusN d.Row = d.P := by
  simp only [benchmark, fee, Data.P, Nat.card_eq_fintype_card]

set_option maxRecDepth 5000 in
private lemma fee_loss (d : Data K σ) :
    let g A L M T := fee A L M T d.MinusN d.DN d.PlusN
    let s := σ.scene
    2 * (g s.A s.L s.M s.T - g s.A s.L0 s.M0 s.T +
      dist s.M s.T * (Real.log (Nat.card d.Row) - Real.log (Nat.card d.Col))) ≤
      3 * σ.n * σ.S ^ 120 := by
  have hS1 : 1 ≤ σ.S := le_trans (by norm_num) σ.hS
  apply loss σ.hS hS1 σ.scene rfl
  · positivity
  · simpa only [Scale.B_eq] using log_card d.size_minus
  · simpa only [Scale.B_eq, Scale.cmask] using log_card d.size_plus
  · simp only [Nat.card_eq_fintype_card]
    exact sub_le_iff_le_add.mpr d.aspect

end OAI.NumberTheory.ABC.Cost.StackBound
end
end
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Cost.StackBound
variable {K : Type} [Field K] [NumberField K] {σ : Scale}
structure InRange (d : Data K σ) (H : ColdPrice K) (z : d.X → 𝓞 K) : Prop where
  ne : algebraMap (𝓞 K) K ∘ z ≠ 0
  lower : d.P - 3 * σ.n * σ.S ^ 120 ≤ H.real d.layout (algebraMap (𝓞 K) K ∘ z)
  upper : H.real d.layout (algebraMap (𝓞 K) K ∘ z) ≤ d.P
private def transport (d : Data K σ) (i : Fin σ.N) : Matrix d.DN d.DN K :=
  piKronecker fun j => (d.R i j).map (algebraMap (𝓞 K) K)
private lemma transport_inv (d : Data K σ) (i : Fin σ.N) :
    ∃ q : Matrix d.DN d.DN K, q * transport d i = (1 : Matrix d.DN d.DN K) := by
  apply IsUnit.exists_left_inv
  apply isUnit_piKronecker
  intro j
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  change ((algebraMap (𝓞 K) K).mapMatrix _).det ≠ 0
  rw [← RingHom.map_det]
  have inj : Function.Injective (algebraMap (𝓞 K) K) := Subtype.val_injective
  exact (map_ne_zero_iff _ inj).mpr (d.det_ne i j)
private lemma block (d : Data K σ)
    (z : d.Blocks) (i : Fin σ.N) (l : d.Alt)
    (hp : ∃ q : Matrix d.Col d.Row K, q * (z i l).map (algebraMap (𝓞 K) K) = 1) :
    Block (algebraMap (𝓞 K) K ∘ d.stack z)
      (fun x : d.DN => d.minus ∘ x) (fun y : d.DN => d.plus ∘ y)
      (transport d i) ((z i l).map (algebraMap (𝓞 K) K))
      (fun y c => (i, l, y, c)) where
  entry _ _ _ _ _ _ := by
    rw [d.map_stack_apply]
    split <;> rfl
  bal_in := balanced_pi d.even_minus
  bal_out := balanced_pi d.even_plus
  card_eq := rfl
  full_transport := drop_dec (transport_inv d i)
  full_probe := drop_dec hp
private lemma copied (d : Data K σ) (z : d.Blocks) :
    Copied (algebraMap (𝓞 K) K ∘ d.stack z) (fun x : d.DN => d.minus ∘ x) := by
  rintro a x ⟨i, l, y, c⟩ b r
  rw [d.map_stack_apply]
  split
  · rename_i h; exact fun _ => h.1
  · exact fun h => (h rfl).elim
private lemma inRange (d : Data K σ) (H : ColdPrice K)
    (z : d.Blocks) (i : Fin σ.N) (l : d.Alt)
    (hp : ∃ q : Matrix d.Col d.Row K, q * (z i l).map (algebraMap (𝓞 K) K) = 1) :
    d.InRange H (d.stack z) := by
  obtain ⟨up, lo⟩ := stackBound H.toPrice
    σ.scene.A σ.scene.L σ.scene.M σ.scene.T _ _ (copied d z)
  specialize lo (mirror σ.scene) (block d z i l hp)
  have value :
      benchmark σ.scene.A σ.scene.L σ.scene.M σ.scene.T d.MinusN d.DN d.PlusN d.Row = d.P :=
    bench_eq d.skeleton
  rw [value] at up lo
  have hne : algebraMap (𝓞 K) K ∘ d.stack z ≠ 0 := by
    intro h
    rw [h, H.val_zero] at lo
    exact WithBot.coe_ne_bot (bot_unique lo)
  rw [H.val_eq_real _ hne, WithBot.coe_le_coe] at up lo
  exact ⟨hne, le_trans (sub_le_sub_left (fee_loss d.skeleton) _) lo, up⟩
theorem inRange_both (d : Data K σ) (H : ColdPrice K) (dec : d.Decodable) :
    (∀ j, 0 < j → d.InRange H (d.U j)) ∧
    ∀ i, d.InRange H (d.C i) := by
  constructor
  · intro j hj
    have hN : 0 < σ.N := Nat.ceil_pos.mpr (Real.exp_pos _)
    let i : Fin σ.N := ⟨0, hN⟩
    obtain ⟨l, hl⟩ := d.another
    apply inRange d H (d.old j) i l
    rw [Data.old, ite_eq_left (show i.val < j from hj)]
    exact d.left_inv_diff dec i l hl
  · intro i
    apply inRange d H (d.spike i (d.probe i d.first)) i d.first
    rw [Data.spike, ite_eq_left ⟨rfl, rfl⟩]
    exact d.left_inv_first dec i
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
end
end

