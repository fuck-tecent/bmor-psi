import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C016Levels

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Raising.Freeze
/-! # Restoring harmonic weights from a uniform block average -/

noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Raise
open Levels Levels.Harmonic Entropy Entropy.Row

/-- Harmonic integral with the conventional zero term at the origin. -/
def harmonic (a : Word) : ℂ := ∑' n : ℕ, a n / (n:ℂ)

namespace Stage

variable (S : Stage) {r : ℝ}

/-- Correction from the reciprocal weight at the cell boundary to the true weight. -/
def ratio (x : S.Sample r) (v : Fin S.N) : ℝ :=
  (x.1.val:ℝ) * S.span / S.point x v

/-- Product expectation over the cells, blocks and sites, with the total
reciprocal mass put back. -/
def integral (g : S.Sample r → Fin S.N → ℂ) : ℂ :=
  (S.total r : ℂ) * cav (S.prob r) (fun x => cav (uniformLaw _) (g x))

/-- Expectation over blocks only. -/
def blockIntegral (g : S.Sample r → ℂ) : ℂ := (S.total r : ℂ) * cav (S.prob r) g

variable {S}

namespace Frame

lemma ratio_error (f : S.Frame r) (x : S.Sample r) (v : Fin S.N) :
    |S.ratio x v - 1| ≤ S.drift := by
  have h₁ : (x.1.val:ℝ) * S.span < S.point x v := by
    exact_mod_cast (S.cell_interval_point x v).1
  have h₂ : (S.point x v:ℝ) ≤ (x.1.val:ℝ) * S.span + S.span := by
    exact_mod_cast (S.cell_interval_point x v).2
  have hp : 0 < (S.point x v:ℝ) := lt_of_le_of_lt (by positivity) h₁
  rw [ratio, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hp).mpr h₁.le))]
  rw [sub_le_comm, le_div_iff₀ hp]
  have hl := (f.span_relative x.1.property).trans (mul_le_mul_of_nonneg_left h₁.le f.drift_pos.le)
  linarith

lemma coefficient (f : S.Frame r) (x : S.Sample r) (v : Fin S.N) :
    S.total r * S.prob r x * uniformLaw (Fin S.N) v * S.ratio x v =
      1 / (S.point x v:ℝ) := by
  have hi : (0:ℝ) < x.1.val := Nat.cast_pos.mpr (f.cell_pos x.1.property)
  have ht := f.total_pos
  have hQ : (0:ℝ) < S.Q := Nat.cast_pos.mpr f.Qpos
  have hN : (0:ℝ) < S.N := Nat.cast_pos.mpr f.Npos
  have hp : (0:ℝ) < S.point x v :=
    Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (S.point_bounds x v).1)
  simp only [prob, uniformLaw, ratio, Fintype.card_fin, span, Nat.cast_mul]
  field_simp

lemma harmonic_eq (f : S.Frame r) {a : Word} (ha : S.Covered r a) :
    harmonic a = S.integral (fun x : S.Sample r => fun v =>
      (S.ratio x v:ℂ) * a (S.point x v)) := by
  let g := fun n : ℕ => a n / (n:ℂ)
  have hs : support g ⊆ Set.range (fun z : S.Sample r × Fin S.N => S.coord z) := by
    intro n hn
    exact ha n fun h => hn (by simp [g, h])
  change (∑' n, g n) = _
  rw [← (S.coord_injective r).tsum_eq hs, tsum_fintype, Fintype.sum_prod_type]
  simp only [integral, cav, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun v _ => ?_
  have he := congrArg Complex.ofReal (f.coefficient x v)
  push_cast at he
  change a (S.point x v) / (S.point x v:ℂ) = _
  rw [div_eq_mul_inv, mul_comm, ← one_div, ← he]
  ring

lemma blockIntegral_norm {T : ℝ} (f : S.Frame r) {g : S.Sample r → ℂ}
    (hg : ‖cav (S.prob r) g‖ ≤ T) : ‖S.blockIntegral g‖ ≤ S.total r * T := by
  rw [blockIntegral, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos f.total_pos]
  exact mul_le_mul_of_nonneg_left hg f.total_pos.le

lemma integral_norm {T : ℝ} (f : S.Frame r) {g : S.Sample r → Fin S.N → ℂ}
    (hg : ∀ x v, ‖g x v‖ ≤ T) : ‖S.integral g‖ ≤ S.total r * T := by
  let : Nonempty (Fin S.N) := ⟨⟨0, f.Npos⟩⟩
  refine f.blockIntegral_norm (norm_cav_le f.prob_nonneg f.prob_sum fun x => ?_)
  exact norm_cav_le uniformLaw_nonneg (sum_uniformLaw _) (hg x)

/-- Uniform bounded-integrand error when the reciprocal weight is frozen. -/
lemma freeze {T : ℝ} (f : S.Frame r) {a : Word} (ha : S.Covered r a)
    (hT : ∀ (x : S.Sample r) v, ‖a (S.point x v)‖ ≤ T) :
    ‖harmonic a - S.integral (fun x : S.Sample r => fun v => a (S.point x v))‖ ≤
      S.total r * (S.drift * T) := by
  rw [f.harmonic_eq ha]
  simp only [integral, ← mul_sub, ← cav_sub]
  refine f.integral_norm (g := fun x : S.Sample r => fun v =>
    (S.ratio x v:ℂ) * a (S.point x v) - a (S.point x v)) ?_
  intro x v
  rw [← sub_one_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (f.ratio_error x v) (hT x v) (norm_nonneg _) f.drift_pos.le

/-- Pairing version, allowing the first argument to be an unbounded
divisibility multiplier. -/
lemma freeze_ip {T : ℝ} (f : S.Frame r) {a b : Word}
    (hab : ∀ n, a n ≠ 0 → b n ≠ 0 → ∃ z : S.Sample r × Fin S.N, S.coord z = n)
    (hT : ∀ (x : S.Sample r) v, ‖a (S.point x v)‖ * ‖b (S.point x v)‖ ≤ T) :
    ‖ip a b - S.blockIntegral (fun x : S.Sample r =>
      pair (fun v => a (S.point x v)) (fun v => b (S.point x v)))‖ ≤
      S.total r * (S.drift * T) := by
  have hc : S.Covered r (fun n => a n * conj (b n)) := by
    intro n hn
    exact hab n (fun ha => hn (by simp [ha])) (fun hb => hn (by simp [hb]))
  exact f.freeze hc (fun x v => by simpa only [norm_mul, Complex.norm_conj] using hT x v)

end Frame
end Stage
end Chowla.Raise
end
end

-- Chowla.Raising.Net
/-! # Uniform approximation of a block by a finite dictionary of scaled words -/

noncomputable section
noncomputable section
open Finset
open Real (exp log)
open scoped Classical

namespace Chowla.Raise

open Levels Empirical

/-- The mesh obtained by averaging `n` waves approximated with tolerance `η`.
The parameter `t` is the exponential moment parameter. -/
def netError (h n : ℕ) (K η t : ℝ) : ℝ :=
  2 * K * (η + 9 * t + log (4 * h) / (n * t))

variable {h n : ℕ} {W : Waves} {K η t L : ℝ}

namespace Empirical

variable {D : Finset Word} {a : Word}

def sample (K : ℝ) (f : Fin n → D) : Word :=
  (K / n) • ∑ i, (f i).val

lemma sample_scaled (hn : 0 < n) (hmem : ∀ d ∈ D, d ∈ W.atoms) (K : ℝ) (f : Fin n → D) :
    W.Scaled K (sample K f) := by
  have hs := scaled_sum (W := W) (k := fun _ => (1:ℝ)) (f := fun i => (f i).val)
    univ (fun _ _ => zero_le_one) (fun i _ => Waves.Scaled.atom (hmem _ (f i).property))
  have ht := hs.scale (K / n)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    div_mul_cancel₀ _ hn', sample] using ht

lemma sample_sub (hn : 0 < n) (K : ℝ) (f : Fin n → D) (a : Word) :
    sample K f - K • a = (K / n : ℝ) • ∑ i, ((f i).val - a) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_sub, smul_smul, div_mul_cancel₀ _ hn']
  rfl

lemma sample_error (hh : 0 < h) (hn : 0 < n) (hK : 0 ≤ K) (ht : 0 < t)
    (f : Fin n → D) (hf : potential h t (∑ i, ((f i).val - a)) ≤
      (4 * (h : ℝ)) * exp (n * (t*η + 9*t^2))) (i : ℕ) (hi : i < h) :
    ‖sample K f i - (K • a) i‖ ≤ netError h n K η t := by
  let v := ∑ i, ((f i).val - a)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh' : (0 : ℝ) < 4 * h := by positivity
  have hb (j : Axis h) :
      axis j v ≤ n * (η + 9 * t + log (4 * h) / (n * t)) := by
    have hj : exp (t * axis j v) ≤ (4 * (h:ℝ)) * exp (n * (t*η + 9*t^2)) :=
      (single_le_sum (f := fun k : Axis h => exp (t * axis k v))
        (fun _ _ => (Real.exp_pos _).le) (mem_univ j)).trans hf
    have hz := Real.log_le_log (Real.exp_pos _) hj
    rw [Real.log_exp, Real.log_mul hh'.ne' (Real.exp_pos _).ne', Real.log_exp] at hz
    apply le_of_mul_le_mul_left _ ht
    refine hz.trans_eq ?_
    field_simp
    ring
  have hi' := norm_le_of_axes hb (⟨i,hi⟩ : Fin h)
  change ‖(sample K f - K • a) i‖ ≤ _
  rw [sample_sub hn, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hi' (div_nonneg hK hn'.le)).trans_eq ?_
  unfold netError
  calc
    _ = (K / n * n) * (2 * (η + 9 * t + log (4 * h) / (n * t))) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hn'.ne']; ring

end Empirical

/-- The logarithmic dictionary size grows by just the sample count. -/
theorem AtomNet.hull (hnet : AtomNet W h η L) (hh : 0 < h) (hn : 0 < n) (hK : 0 ≤ K)
    (ht : 0 < t) (ht' : t ≤ 1/3) :
    HullNet W h K (netError h n K η t) (n * L) := by
  obtain ⟨D,hD,hcard,hmem,hclose⟩ := hnet
  let : Nonempty D := hD.coe_sort
  let T := (univ : Finset (Fin n → D)).image (sample K)
  have hT : T.Nonempty := univ_nonempty.image _
  refine ⟨T, hT, ?_, ?_, ?_⟩
  · have hc : T.card ≤ D.card ^ n := by
      simpa [Fintype.card_fun] using
        (card_image_le (s := (univ : Finset (Fin n → D))) (f := sample K))
    have ht : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr hT
    have hl : log T.card ≤ log ((D.card : ℝ) ^ n) :=
      Real.log_le_log ht (by exact_mod_cast hc)
    rw [Real.log_pow] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left hcard (by positivity))
  · intro d hd
    obtain ⟨f,_,rfl⟩ := mem_image.mp hd
    exact sample_scaled hn hmem K f
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨f,hf⟩ := empirical hD hmem hclose ha ht.le ht' n
    exact ⟨_, mem_image_of_mem (sample K) (mem_univ f), sample_error hh hn hK ht f hf⟩

end Chowla.Raise
end
end

-- Chowla.Raising.Residue
/-! # Exact joint residue law on a full period of aligned blocks -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Raise
open Levels Entropy Entropy.Row

/-- Adjoint single-prime row in harmonic weights. -/
def lifted (p : ℕ) (a : Word) : Word :=
  fun n => if p ∣ n then -(p:ℂ) * a (n / p) else 0

namespace Stage.Valid

variable {S : Stage} {r : ℝ} (h : S.Valid)

/-- Residue making the shifted coordinate divisible by `p`. -/
def residue (p : S.P) (x : S.Sample r) : Fin p.val :=
  ⟨(p.val - S.start x % p.val) % p.val, Nat.mod_lt _ (h.prime _ p.property).pos⟩

def offset (p : S.P) (x : S.Sample r) : ℕ := (S.start x + (h.residue p x).val) / p.val

def raw (a : Word) (p : S.P) (x : S.Sample r) : Word :=
  fun t => -a (h.offset p x + t)

lemma divisible (p : S.P) (x : S.Sample r) :
    p.val ∣ S.start x + (h.residue p x).val := by
  have he : S.start x + (h.residue p x).val ≡
      S.start x % p.val + (p.val - S.start x % p.val) [MOD p.val] :=
    (Nat.mod_modEq _ _).symm.add (Nat.mod_modEq _ _)
  rw [Nat.add_sub_of_le (Nat.mod_lt _ (h.prime _ p.property).pos).le] at he
  exact Nat.modEq_zero_iff_dvd.mp (he.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))

lemma offset_pos (p : S.P) (x : S.Sample r) : 0 < h.offset p x :=
  Nat.div_pos (Nat.le_of_dvd (by unfold start; omega) (h.divisible p x))
    (h.prime _ p.property).pos

lemma residue_iff (p : S.P) (x : S.Sample r) (v : Fin S.N) :
    p.val ∣ S.point x v ↔ v.val % p.val = (h.residue p x).val := by
  have hd := Nat.modEq_zero_iff_dvd.mpr (h.divisible p x)
  have he : p.val ∣ S.point x v ↔ v.val ≡ (h.residue p x).val [MOD p.val] := by
    constructor
    · intro hv
      exact Nat.ModEq.add_left_cancel' (S.start x) ((Nat.modEq_zero_iff_dvd.mpr hv).trans hd.symm)
    · intro hv
      exact Nat.modEq_zero_iff_dvd.mp ((hv.add_left _).trans hd)
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (h.residue p x).isLt] at he

lemma div_point (p : S.P) (x : S.Sample r) (v : Fin S.N)
    (hv : p.val ∣ S.point x v) :
    S.point x v / p.val = h.offset p x + v.val / p.val := by
  have he : S.point x v = p.val * (h.offset p x + v.val / p.val) := by
    rw [Nat.mul_add, offset, Nat.mul_div_cancel' (h.divisible p x),
      ← (h.residue_iff p x v).mp hv, Nat.add_assoc, Nat.mod_add_div]
    rfl
  rw [he, Nat.mul_div_cancel_left _ (h.prime _ p.property).pos]

lemma response_raw (p : S.P) (x : S.Sample r) (v : Fin S.N) (a : Word) :
    response (h.residue p) (h.raw a p) x v = lifted p.val a (S.point x v) := by
  by_cases hv : p.val ∣ S.point x v
  · simp [response, raw, lifted, spike, hv, (h.residue_iff p x v).mp hv, h.div_point p x v hv]
  · simp [response, lifted, spike, hv, mt (h.residue_iff p x v).mpr hv]

include h in
lemma index_lt (p : S.P) (v : Fin S.N) : v.val / p.val < S.h := by
  rw [Nat.div_lt_iff_lt_mul (h.prime _ p.property).pos, Nat.mul_comm]
  exact v.isLt.trans_le (Nat.mul_le_mul_right _ (h.lower _ p.property))

lemma residue_bijective (i : S.cells r) :
    Function.Bijective (fun j : Fin S.Q => fun p : S.P => h.residue p (i,j)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, Fintype.card_congr (Equiv.ofBijective _ (Erase.residues_bijective h.prime))⟩
  intro u v he
  apply (Erase.residues_bijective h.prime).injective
  funext p
  apply Fin.ext
  have hu := Nat.modEq_zero_iff_dvd.mpr (h.divisible p (i,u))
  have hv := Nat.modEq_zero_iff_dvd.mpr (h.divisible p (i,v))
  have he' : h.residue p (i,u) = h.residue p (i,v) := congrFun he p
  rw [he'] at hu
  have h₁ := Nat.ModEq.add_right_cancel' _ (hu.trans hv.symm)
  have h₂ := Nat.ModEq.add_right_cancel' 1 h₁
  have h₃ := Nat.ModEq.cancel_right_of_coprime (h.coprime _ p.property) h₂
  exact Nat.ModEq.add_left_cancel' (i.val * S.Q) h₃

end Stage.Valid

namespace Stage.Frame

variable {S : Stage} {r : ℝ}

/-- Every residue vector has exactly the independent uniform probability. -/
lemma residue_atom (f : S.Frame r) (b : ∀ p : S.P, Fin p.val) :
    atom (S.prob r) (fun x p => f.residue p x) b =
      1 / Fintype.card (∀ p : S.P, Fin p.val) := by
  have hc : Fintype.card (Fin S.Q) = Fintype.card (∀ p : S.P, Fin p.val) :=
    Fintype.card_congr (Equiv.ofBijective _ (Erase.residues_bijective f.prime))
  rw [atom, Fintype.sum_prod_type]
  calc
    _ = ∑ i : S.cells r, (1 / (i.val:ℝ)) / S.total r * (Fintype.card (Fin S.Q) : ℝ)⁻¹ := by
      refine sum_congr rfl fun i _ => ?_
      let g := fun j : Fin S.Q => fun p : S.P => f.residue p (i,j)
      have hg : Function.Bijective g := f.residue_bijective i
      obtain ⟨j,rfl⟩ := hg.surjective b
      change (∑ u, if g u = g j then S.prob r (i,u) else 0) = _
      simp only [hg.injective.eq_iff, sum_ite_eq', mem_univ, ite_true]
      rfl
    _ = _ := by
      rw [← sum_mul, ← sum_div, sum_coe_sort (S.cells r) (fun i => 1 / (i:ℝ)), hc]
      change S.total r / S.total r * _ = _
      rw [div_self f.total_pos.ne', one_mul, one_div]

end Stage.Frame
end Chowla.Raise
end
end

-- Chowla.Raising.Adjoint
/-! # Exact harmonic identities for single prime rows -/

noncomputable section
noncomputable section
open Function Finset
open scoped ComplexConjugate

namespace Chowla.Raise

open Levels Levels.Harmonic Levels.Band Entropy.Row

lemma ip_self (a : Word) : ip a a = ((size a ^ 2 : ℝ) : ℂ) := by
  rw [ip, size_sq, cross, Complex.ofReal_tsum]
  exact tsum_congr fun n => by
    rw [term, ← Complex.normSq_apply, Complex.mul_conj, Complex.ofReal_div, Complex.ofReal_natCast]

lemma ip_cav_left {I : Type*} [Fintype I] (w : I → ℝ) (a : I → Word)
    {b : Word} (hb : HasFiniteSupport b) :
    ip (fun n => cav w (fun i => a i n)) b = cav w (fun i => ip (a i) b) := by
  have hs : ∀ i ∈ (univ : Finset I), Summable fun n : ℕ =>
      (w i : ℂ) * (a i n * conj (b n) / (n : ℂ)) :=
    fun i _ => (ip_summable (a i) hb).mul_left _
  simp only [ip, cav, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  exact tsum_congr fun n => by simp only [sum_mul, Finset.sum_div, mul_assoc, mul_div_assoc]

lemma ip_cav_right {I : Type*} [Fintype I] (w : I → ℝ) (a : Word)
    {b : I → Word} (hb : ∀ i, HasFiniteSupport (b i)) :
    ip a (fun n => cav w (fun i => b i n)) = cav w (fun i => ip a (b i)) := by
  have hs : ∀ i ∈ (univ : Finset I), Summable fun n : ℕ =>
      (w i : ℂ) * (a n * conj (b i n) / (n : ℂ)) :=
    fun i _ => (ip_summable a (hb i)).mul_left _
  simp only [ip, cav, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun n => ?_
  simp only [map_sum, map_mul, Complex.conj_ofReal, mul_sum, Finset.sum_div]
  exact sum_congr rfl fun _ _ => by ring

/-- Substitution along the common multiple of two distinct prime rows. -/
lemma ip_lifted {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (a : Word) :
    ip (lifted p a) (lifted q a) = ip (dilate q a) (dilate p a) := by
  let g := fun n : ℕ => lifted p a n * conj (lifted q a n) / (n:ℂ)
  have hi : Injective (fun m : ℕ => p*q*m) :=
    fun _ _ h => Nat.mul_left_cancel (Nat.mul_pos hp hq) h
  have hs : support g ⊆ Set.range (fun m : ℕ => p*q*m) := by
    intro n hn
    have hd₁ : p ∣ n := by
      by_contra h
      exact hn (by simp [g, lifted, h])
    have hd₂ : q ∣ n := by
      by_contra h
      exact hn (by simp [g, lifted, h])
    obtain ⟨m,hm⟩ := hcop.mul_dvd_of_dvd_of_dvd hd₁ hd₂
    exact ⟨m,hm.symm⟩
  change (∑' n, g n) = _
  rw [← hi.tsum_eq hs, ip]
  refine tsum_congr fun n => ?_
  have h₁ : p ∣ p*q*n := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have h₂ : q ∣ p*q*n := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have h₃ : p*q*n/p = q*n := by rw [mul_assoc, Nat.mul_div_cancel_left _ hp]
  have h₄ : p*q*n/q = p*n := by rw [mul_comm p, mul_assoc, Nat.mul_div_cancel_left _ hq]
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [g, lifted, h₁, h₂, ite_true, h₃, h₄, map_mul, map_neg, map_natCast,
    Nat.cast_mul, dilate]
  field_simp

lemma lifted_window {X Y r ξ : ℝ} {p : ℕ} {a : Word}
    (hξ : 0 ≤ ξ) (hl : Y ≤ (p:ℝ)*X)
    (hu : (p:ℝ)*X ≤ Y * 2^ξ) (ha : InWindow X r a) :
    InWindow Y (r+ξ) (lifted p a) := by
  intro n hn
  have hd : p ∣ n := by
    by_contra h
    exact hn (by simp [lifted,h])
  have hv : a (n / p) ≠ 0 := fun h => hn (by simp [lifted, h])
  obtain ⟨h₁,h₂⟩ := ha _ hv
  have he : (p:ℝ) * ((n/p:ℕ):ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hd
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  constructor
  · calc
      _ ≤ p * X := hl
      _ ≤ (p:ℝ) * (((n/p:ℕ):ℝ)*2^r) := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)
      _ = (n:ℝ)*2^r := by rw [← mul_assoc, he]
      _ ≤ _ := by
        rw [← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) hξ)
  · calc
      _ = (p:ℝ)*((n/p:ℕ):ℝ) := he.symm
      _ ≤ p * (X * 2^r) := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)
      _ ≤ Y * 2^ξ * 2^r := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hu (by positivity)
      _ = _ := by ring

lemma dilate_window {X r : ℝ} {p : ℕ} {a : Word}
    (hp : 0 < p) (ha : InWindow X r a) : InWindow (X / p) r (dilate p a) := by
  intro n hn
  obtain ⟨hl,hu⟩ := ha (p*n) hn
  rw [Nat.cast_mul] at hl hu
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  constructor
  · rw [div_le_iff₀ hp']
    exact hl.trans_eq (by ring)
  · rw [div_mul_eq_mul_div, le_div_iff₀ hp', mul_comm]
    exact hu

lemma diagonal_bound {X r K : ℝ} {p : ℕ} {a : Word}
    (hp : 0 < p) (hX : 0 < X) (hr : r ≤ 3) (ha : InWindow X r a)
    (hb : ∀ n, ‖a n‖ ≤ K) :
    ‖ip (dilate p a) (dilate p a)‖ ≤ 64 * K^2 := by
  have hX' : 0 < X / p := div_pos hX (Nat.cast_pos.mpr hp)
  obtain ⟨T,hT,ht⟩ := (dilate_window hp ha).supported64 hX' hr
  rw [ip_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), size_eq_sum ht]
  calc
    _ ≤ ∑ n ∈ T, (1 / (n:ℝ)) * K^2 := by
      refine sum_le_sum fun n _ => ?_
      rw [term, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb _) _)
        (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using hT.harmonic) (sq_nonneg _)

end Chowla.Raise
end
end

-- Chowla.Raising.Lowering
/-! # Prime sums, the harmonic off-diagonal identity, and its diagonal error -/

noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Raise

open Levels Levels.Harmonic Levels.Band Entropy.Row

lemma dilate_finite {p : ℕ} (hp : 0 < p) {a : Word} (ha : HasFiniteSupport a) :
    HasFiniteSupport (dilate p a) := by
  have hh := ha.fun_comp_of_injective (show Injective (fun n => p*n) from
    fun _ _ he => Nat.mul_left_cancel hp he)
  exact hh

lemma ip_neg_neg (a b : Word) : ip (-a) (-b) = ip a b := by
  simp [ip]

namespace Stage

variable (S : Stage)

/-- The negative prime restriction written as a finite mixture. -/
lemma lower_cav (a : Word) :
    U S.P a = fun n => cav S.w (fun p => (-dilate p.val a) n) := by
  funext n
  rw [U_eq, cav, ← sum_coe_sort S.P (fun p => weight S.P p • a (p*n))]
  simp only [w, Complex.real_smul, Pi.neg_apply, dilate, mul_neg, sum_neg_distrib]

lemma lower_point (a : Word) (n : ℕ) :
    U S.P a n = -cav S.w (fun p => a (p.val*n)) := by
  simp only [S.lower_cav, cav, Pi.neg_apply, dilate, mul_neg, sum_neg_distrib]

/-- Sum of the actual off-diagonal row pairings in harmonic weights. -/
def off (a : Word) : ℂ :=
  cav S.w fun j => cav S.w fun i =>
    if i = j then 0 else ip (lifted i.val a) (lifted j.val a)

variable {S} {a : Word} {K r : ℝ}

namespace Valid

lemma weight_mul (h : S.Valid) (p : S.P) :
    S.w p * p.val = (mass S.P)⁻¹ := by
  have hp : (p.val:ℝ) ≠ 0 := by exact_mod_cast (h.prime _ p.property).ne_zero
  rw [w, weight, one_div, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hp, mul_one]

lemma transport_eq (h : S.Valid) (a : Word) (n : ℕ) :
    transport S.P a n = cav S.w (fun p => lifted p.val a n) := by
  rw [transport, ← sum_coe_sort S.P (fun p =>
    if p ∣ n then -(mass S.P:ℂ)⁻¹ * a (n/p) else 0)]
  refine sum_congr rfl fun p _ => ?_
  by_cases hd : p.val ∣ n
  · have he := congrArg Complex.ofReal (h.weight_mul p)
    push_cast at he
    simp only [lifted, ite_eq_left hd, ← mul_assoc, mul_neg, he]
  simp [lifted, hd]

lemma mark_eq (h : S.Valid) (n : ℕ) :
    mark S.P n = avg S.w (fun p => if p.val ∣ n then (p.val:ℝ) else 0) := by
  rw [mark, ← sum_coe_sort S.P (fun p => if p ∣ n then (1:ℝ) else 0), mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases hd : p.val ∣ n <;> simp [hd, h.weight_mul]

lemma lifted_bound (h : S.Valid) (hb : ∀ n, ‖a n‖ ≤ K) (p : S.P) (n : ℕ) :
    ‖lifted p.val a n‖ ≤ 2 * S.B * K := by
  have hk : 0 ≤ K := (norm_nonneg _).trans (hb n)
  by_cases hd : p.val ∣ n
  · rw [lifted, ite_eq_left hd, norm_mul, norm_neg, Complex.norm_natCast]
    exact mul_le_mul (by exact_mod_cast h.prime_le p.property) (hb _) (norm_nonneg _) (by positivity)
  rw [lifted, ite_eq_right hd, norm_zero]
  positivity

lemma transport_bound (h : S.Valid) (hb : ∀ n, ‖a n‖ ≤ K) (n : ℕ) :
    ‖transport S.P a n‖ ≤ 2 * S.B * K := by
  rw [h.transport_eq]
  exact norm_cav_le S.w_nonneg h.weight_sum (fun p => h.lifted_bound hb p n)

lemma mark_bound (h : S.Valid) (n : ℕ) : ‖(mark S.P n:ℂ) - 1‖ ≤ 3 * S.B := by
  have hm : mark S.P n ≤ 2 * S.B := by
    rw [h.mark_eq]
    refine avg_le S.w_nonneg h.weight_sum fun p => ?_
    split
    · exact_mod_cast h.prime_le p.property
    positivity
  have hm₀ : 0 ≤ mark S.P n := by
    rw [h.mark_eq]
    exact avg_nonneg S.w_nonneg fun p => ite_nonneg (Nat.cast_nonneg _) le_rfl
  have hB : (1:ℝ) ≤ S.B := by exact_mod_cast h.base
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm₀]
  linarith

lemma size_lower (h : S.Valid) (ha : HasFiniteSupport a) :
    ((size (U S.P a) ^ 2 : ℝ) : ℂ) =
      cav S.w fun j => cav S.w fun i => ip (dilate j.val a) (dilate i.val a) := by
  have hf (i : S.P) : HasFiniteSupport (-dilate i.val a) :=
    (dilate_finite (h.prime _ i.property).pos ha).neg
  calc
    _ = ip (U S.P a) (U S.P a) := (ip_self _).symm
    _ = cav S.w fun j => ip (-dilate j.val a) (U S.P a) := by
      rw [← ip_cav_left S.w (fun j => -dilate j.val a) (finite_U h.prime ha), S.lower_cav]
    _ = _ := by
      refine cav_congr fun j => ?_
      rw [S.lower_cav, ip_cav_right (b := fun i : S.P => -dilate i.val a) S.w _ hf]
      exact cav_congr fun _ => ip_neg_neg _ _

lemma lifted_cover (h : S.Valid) (ha : InWindow S.X r a) (i : S.P) :
    InWindow S.Y (r+S.ξ) (lifted i.val a) :=
  lifted_window h.width (h.edge.range _ i.property).1 (h.edge.range _ i.property).2 ha

end Valid

lemma Frame.off_error (f : S.Frame r) (ha : InWindow S.X r a) (hb : ∀ n, ‖a n‖ ≤ K) :
    ‖S.off a - ((size (U S.P a) ^ 2 : ℝ) : ℂ)‖ ≤ 2 / S.P.card * (64 * K^2) := by
  rw [f.size_lower ha.finite, off, ← cav_sub]
  refine norm_cav_le S.w_nonneg f.weight_sum fun j => ?_
  rw [← cav_sub]
  refine (norm_cav_le_avg S.w_nonneg _).trans ?_
  refine le_trans (b := avg S.w (fun i => if i = j then 64 * K^2 else 0)) ?_ ?_
  · refine avg_mono S.w_nonneg fun i => ?_
    by_cases hij : i = j
    · subst i
      simp only [ite_true, zero_sub, norm_neg]
      exact diagonal_bound (f.prime _ j.property).pos f.center f.hi ha hb
    · have hc := f.geo.hcop i j hij
      simp only [ite_eq_right hij,
        ip_lifted (f.prime _ i.property).pos (f.prime _ j.property).pos hc, sub_self, norm_zero,
        le_refl]
  · simpa [avg, mul_ite] using
      mul_le_mul_of_nonneg_right (f.weight_max j) (by positivity : 0 ≤ 64 * K^2)

end Stage
end Chowla.Raise
end
end

-- Chowla.Raising.Jensen
/-! # The marked upper bound for the norm of the lowered word -/

noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Raise
open Levels Levels.Harmonic Levels.Band Entropy Entropy.Row

/-- Pointwise squared modulus regarded as a complex test. -/
def squares (c : Word) : Word := fun n => ((‖c n‖ ^ 2 : ℝ) : ℂ)

lemma squares_finite {c : Word} (hc : HasFiniteSupport c) : HasFiniteSupport (squares c) :=
  Set.Finite.subset hc (fun n hn h => hn (by simp [squares, h]))

lemma ip_squares (c : Word) : ip 1 (squares c) = ((size c ^ 2 : ℝ) : ℂ) := by
  rw [← ip_self]
  exact tsum_congr fun n => by simp [squares, Complex.mul_conj']

lemma term_sq (a : Word) (n : ℕ) : term a a n = ‖a n‖ ^ 2 / n := by
  rw [term, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]

namespace Stage.Valid

variable {S : Stage} {c : Word}

lemma lower_jensen_point (h : S.Valid) (c : Word) (n : ℕ) :
    term (U S.P c) (U S.P c) n ≤
    ∑ p : S.P, S.w p * term (dilate p.val c) (dilate p.val c) n := by
  simp only [term_sq, S.lower_point, norm_neg, ← mul_div_assoc, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hv := norm_cav_le_avg S.w_nonneg (fun p => c (p.val*n))
  exact (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans
    (sq_mean_le_mean_sq S.w_nonneg h.weight_sum (fun p => ‖c (p.val*n)‖))

lemma lower_jensen (h : S.Valid) (hc : HasFiniteSupport c) :
    size (U S.P c) ^ 2 ≤ avg S.w (fun p => size (dilate p.val c) ^ 2) := by
  have hs : ∀ p ∈ (univ : Finset S.P), Summable (fun n =>
      S.w p * term (dilate p.val c) (dilate p.val c) n) :=
    fun p _ => (summable_term (dilate_finite (h.prime _ p.property).pos hc) _).mul_left _
  simp only [size_sq, cross, avg, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  exact (summable_term (finite_U h.prime hc) _).tsum_le_tsum
    (h.lower_jensen_point c) (summable_sum hs)

lemma marked_squares (h : S.Valid) (hc : HasFiniteSupport c) :
    ip (fun n => (mark S.P n:ℂ)) (squares c) =
      (avg S.w (fun p => size (dilate p.val c) ^ 2) : ℂ) := by
  have he : (fun n => (mark S.P n:ℂ)) = transport S.P (-1) := by
    funext n
    rw [mark, transport, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases hd : p ∣ n <;> simp [hd]
  have hfin (i : S.P) : HasFiniteSupport (-dilate i.val (squares c)) :=
    (dilate_finite (h.prime _ i.property).pos (squares_finite hc)).neg
  rw [he, ip_transport h.prime (squares_finite hc), S.lower_cav,
    ip_cav_right (b := fun i : S.P => -dilate i.val (squares c)) S.w _ hfin, ← cav_ofReal]
  refine cav_congr fun i => ?_
  rw [ip_neg_neg]
  exact ip_squares (dilate i.val c)

/-- Jensen followed by substitution. The extra term is a single pairing of
the centered mark against the squared word. -/
lemma lower_size_bound (h : S.Valid) (hc : HasFiniteSupport c) :
    size (U S.P c) ^ 2 ≤ size c ^ 2 +
      ‖ip (fun n => (mark S.P n:ℂ) - 1) (squares c)‖ := by
  have he := ip_mark_diff (f := (1 : Word)) S.P (squares_finite hc)
  simp only [Pi.one_apply, one_mul] at he
  rw [he, h.marked_squares hc, ip_squares, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (h.lower_jensen hc).trans (sub_le_iff_le_add'.mp (le_abs_self _))

end Stage.Valid
end Chowla.Raise
end
end

-- Chowla.Raising.Rounding
/-! # Rounding the sampled lower rows

Each individual row reads at most two consecutive aligned lower blocks.
Rounding these rows in their local coordinates gives a uniform finite
dictionary. The error will be charged only after averaging the row weights.
-/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise
open Levels Levels.Harmonic Entropy Entropy.Row

lemma dictionary_entropy {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    {q : ℕ} (hq : 0 < q) (b : Ω → Fin q) {D : Finset Word} (hD : D.Nonempty)
    (v : Ω → Word) (hv : ∀ x, v x ∈ D) :
    entropy p (joint b v) ≤ Real.log q + Real.log D.card := by
  let d := fun x => (⟨v x, hv x⟩ : D)
  have he : entropy p (joint b v) = entropy p (joint b d) :=
    entropy_congr (fun i j => by simp [d])
  rw [he]
  refine (ent_le_card hp).trans_eq ?_
  rw [hp1, one_mul, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul]
  exact Real.log_mul (by exact_mod_cast hq.ne') (by exact_mod_cast (card_pos.mpr hD).ne')

namespace Stage

variable {S : Stage} {r : ℝ} {W : Waves} {a : Word} {K δ D L : ℝ}

/-- Common entropy limit for residue and dictionary word. -/
def messageCap (S : Stage) (L : ℝ) : ℝ := Real.log (2 * (S.B:ℝ)) + L

/-- Error parameter in the finite conditioning lemma, with exact uniform
initial residues. -/
def infoError (S : Stage) (D : ℝ) : ℝ :=
  rowError S.P.card (overlapCap S.N S.B) D 0

/-- A table of approximations of the lower rows on the sampled grid. -/
structure Rounded (f : S.Frame r) (W : Waves) (a : Word) (K δ D : ℝ) where
  words : S.P → S.Sample r → Word
  cost : ∀ i x, W.Scaled (2*K) (words i x)
  close : ∀ i x t, t < S.h → ‖words i x t - f.raw a i x t‖ ≤ δ
  entropy : ∀ i, Entropy.entropy (S.prob r) (joint (f.residue i) (words i)) ≤ D

lemma Frame.rounded (f : S.Frame r) (hW : Relative W)
    (ha : W.Aligned S.h K a) (hnet : HullNet W S.h (2*K) δ L) :
    Nonempty (Rounded f W a K δ (S.messageCap L)) := by
  obtain ⟨T,hT,hlog,hcost,hcover⟩ := hnet
  have hs (i : S.P) (x : S.Sample r) :
      ∃ d ∈ T, ∀ t < S.h, ‖d t - f.raw a i x t‖ ≤ δ := by
    obtain ⟨v,hv,he⟩ := hW.segment (f.offset_pos i x) f.length ha
    obtain ⟨d,hd,hh⟩ := hcover v hv
    refine ⟨d,hd,fun t ht => ?_⟩
    simpa only [Valid.raw, he t ht] using hh t ht
  choose u hu hclose using hs
  refine ⟨⟨u, fun i x => hcost _ (hu i x), hclose, ?_⟩⟩
  intro i
  have hp := (f.prime _ i.property).pos
  refine (dictionary_entropy f.prob_nonneg f.prob_sum hp _ hT _ (hu i)).trans ?_
  exact add_le_add (Real.log_le_log (Nat.cast_pos.mpr hp)
    (by exact_mod_cast f.prime_le i.property)) hlog

namespace Rounded

variable {f : S.Frame r} (R : Rounded f W a K δ D)

/-- The finite row experiment for this table. -/
abbrev experiment : Family (S.Sample r) S.P where
  N := S.N
  P := S.B
  q := fun i => i.val
  p := S.prob r
  w := S.w
  b := f.residue
  a := R.words
  K := 2*K
  D := D
  W := 2
  χ := 0

lemma epsilon : R.experiment.ε = S.infoError D := by
  simp only [Family.ε, infoError, Fintype.card_coe]

lemma word_bound (hK : 0 ≤ K) (i : S.P) (x : S.Sample r) (t : ℕ) :
    ‖R.words i x t‖ ≤ 2*K := (R.cost i x).bound (by positivity) t

lemma hypotheses (hK : 0 ≤ K) (hD : 1 ≤ D) (he : S.infoError D ≤ 1) :
    R.experiment.Hyp := by
  refine ⟨f.geo, f.prob_nonneg, f.prob_sum, S.w_nonneg, f.weight_sum, f.weight_max,
    hD, le_rfl, by norm_num [experiment], ?_, R.epsilon.trans_le he,
    R.word_bound hK, R.entropy, ?_⟩
  · change 0 ≤ 2*K
    positivity
  · change ∀ b : ∀ i : S.P, Fin i.val, atom (S.prob r) (fun x i => f.residue i x) b ≤
      (1+0) / Fintype.card (∀ i : S.P, Fin i.val)
    intro b
    rw [f.residue_atom, add_zero]

lemma row_distance (i : S.P) (x : S.Sample r) (v : Fin S.N) :
    ‖R.experiment.row i x v - lifted i.val a (S.point x v)‖ ≤ spike (f.residue i x) v * δ := by
  rw [← f.response_raw]
  change ‖response (f.residue i) (R.words i) x v - response (f.residue i) (f.raw a i) x v‖ ≤ _
  rw [response, response, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (spike_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (R.close i x _ (f.index_lt i v)) (spike_nonneg ..)

lemma mark_eq (x : S.Sample r) (v : Fin S.N) :
    R.experiment.ν x v = (Band.mark S.P (S.point x v) : ℂ) := by
  change cav S.w (fun i => (spike (f.residue i x) v : ℂ)) = _
  rw [cav_ofReal, f.mark_eq]
  congr 1
  exact avg_congr fun i => by simp only [spike, f.residue_iff]

end Rounded
end Stage
end Chowla.Raise
end
end

-- Chowla.Raising.Pointwise
/-! # Local block error estimates for rounding and approximation -/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chowla.Raise
open Entropy Entropy.Row

variable {N : ℕ} {K T δ E : ℝ} {a b c d z : Fin N → ℂ}

lemma pair_sub_right (a b c : Fin N → ℂ) : pair a (b-c) = pair a b - pair a c := by
  simp only [pair, Pi.sub_apply, map_sub, mul_sub, cav_sub]

lemma row_test_change {p : ℕ} {s : Fin p} (hN : 0 < N) (hp : p ≤ 2*N)
    (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (h : ∀ n, ‖a n - b n‖ ≤ spike s n * δ) (hz : ∀ n, ‖z n‖ ≤ T) :
    ‖pair (a-b) z‖ ≤ 3 * (δ * T) := by
  refine (norm_pair_le _ _).trans ?_
  refine le_trans (b := avg (uniformLaw (Fin N)) (fun v => spike s v * (δ*T))) ?_ ?_
  · refine avg_mono uniformLaw_nonneg fun v => ?_
    rw [← mul_assoc]
    exact mul_le_mul (h v) (hz v) (norm_nonneg _) (mul_nonneg (spike_nonneg ..) hδ)
  · rw [avg_mul]
    exact mul_le_mul_of_nonneg_right (spike_mean_le hN hp s) (mul_nonneg hδ hT)

lemma product_change (a b c d : ℂ) :
    ‖a * conj b - c * conj d‖ ≤ ‖a-c‖ * ‖b‖ + ‖c‖ * ‖b-d‖ := by
  rw [show a * conj b - c * conj d = (a-c) * conj b + c * conj (b-d) by
    rw [map_sub]; ring]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj])

lemma row_pair_change {p q : ℕ} {s : Fin p} {t : Fin q} (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (ha : ∀ n, ‖a n - c n‖ ≤ spike s n * δ) (hb : ∀ n, ‖b n - d n‖ ≤ spike t n * δ)
    (hc : ∀ n, ‖c n‖ ≤ spike s n * K) (hb' : ∀ n, ‖b n‖ ≤ spike t n * (2*K)) :
    ‖pair a b - pair c d‖ ≤ (3*K*δ) * overlap N s t := by
  unfold Chowla.Entropy.Row.overlap
  rw [pair, pair, ← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg uniformLaw_nonneg _).trans (avg_mono uniformLaw_nonneg fun v => ?_)
  refine (product_change ..).trans ?_
  have h₁ := mul_le_mul (ha v) (hb' v) (norm_nonneg _) (mul_nonneg (spike_nonneg ..) hδ)
  have h₂ := mul_le_mul (hc v) (hb v) (norm_nonneg _) (mul_nonneg (spike_nonneg ..) hK)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

lemma avg_distance (hN : 0 < N) (hE : 0 ≤ E) (he : energy (a-b) ≤ E^2) :
    avg (uniformLaw _) (fun v => ‖(a-b) v‖) ≤ E := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have h := Real.le_sqrt_of_sq_le
    ((sq_mean_le_mean_sq uniformLaw_nonneg (sum_uniformLaw (Fin N))
      (fun v => ‖(a-b) v‖)).trans he)
  rwa [Real.sqrt_sq hE] at h

lemma pair_distance_left (hN : 0 < N) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (he : energy (a-b) ≤ E^2) (hz : ∀ v, ‖z v‖ ≤ K) :
    ‖pair a z - pair b z‖ ≤ E*K := by
  rw [← pair_sub]
  refine (norm_pair_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (avg_distance hN hE he) hK)
  rw [← avg_mul]
  exact avg_mono uniformLaw_nonneg fun v => mul_le_mul_of_nonneg_left (hz v) (norm_nonneg _)

lemma pair_distance_right (hN : 0 < N) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (he : energy (a-b) ≤ E^2) (hz : ∀ v, ‖z v‖ ≤ K) :
    ‖pair z a - pair z b‖ ≤ E*K := by
  rw [← pair_sub_right]
  refine (norm_pair_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (avg_distance hN hE he) hK)
  rw [← avg_mul]
  refine avg_mono uniformLaw_nonneg fun v => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hz v) (norm_nonneg _)

lemma energy_distance (hN : 0 < N) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (he : energy (a-b) ≤ E^2) (ha : ∀ v, ‖a v‖ ≤ K) (hb : ∀ v, ‖b v‖ ≤ K) :
    ‖(energy a:ℂ) - (energy b:ℂ)‖ ≤ 2*(E*K) := by
  rw [← pair_self, ← pair_self, two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (pair b a) _).trans
    (add_le_add (pair_distance_left hN hE hK he ha) (pair_distance_right hN hE hK he hb))

end Chowla.Raise
end
end

-- Chowla.Raising.Compare
/-! # Error of the local row rounding after averaging the divisibility weights -/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise.Stage
open Levels Levels.Harmonic Entropy Entropy.Row

variable (S : Stage) {r : ℝ}

/-- Restrict a sequence to a sampled block, in local zero-based coordinates. -/
def tile (a : Word) (x : S.Sample r) : Fin S.N → ℂ := fun v => a (S.point x v)

/-- Raw off-diagonal average with the reciprocal weights frozen. -/
def localOff (r : ℝ) (a : Word) : ℂ :=
  cav S.w fun j => cav S.w fun i => cav (S.prob r) fun x =>
    if i = j then 0 else pair (S.tile (lifted i.val a) x) (S.tile (lifted j.val a) x)

variable {S} {W : Waves} {a : Word} {K δ D : ℝ} {f : S.Frame r}

lemma tile_assemble (u : S.Sample r → Word) (x : S.Sample r) :
    S.tile (S.assemble u) x = (fun n => u x n.val) := funext (S.assemble_point u x)

lemma Valid.tile_transport (h : S.Valid) (a : Word) (x : S.Sample r) :
    S.tile (transport S.P a) x = fun v => cav S.w (fun i => S.tile (lifted i.val a) x v) :=
  funext (fun _ => h.transport_eq _ _)

namespace Rounded

variable (R : Rounded f W a K δ D)

lemma test_round {T : ℝ} (hδ : 0 ≤ δ) (hT : 0 ≤ T) (x : S.Sample r)
    {Z : Fin S.N → ℂ} (hZ : ∀ v, ‖Z v‖ ≤ T) :
    ‖pair (R.experiment.B x - S.tile (transport S.P a) x) Z‖ ≤ 3 * (δ*T) := by
  rw [pair_sub, f.tile_transport]
  change ‖pair (fun v => cav S.w (fun i => R.experiment.row i x v)) Z - _‖ ≤ _
  rw [pair_cav_left, pair_cav_left, ← cav_sub]
  refine norm_cav_le S.w_nonneg f.weight_sum fun i => ?_
  rw [← pair_sub]
  exact row_test_change f.Npos (f.geo.small i) hδ hT (R.row_distance i x) hZ

lemma row_norm (hK : 0 ≤ K) (i : S.P) (x : S.Sample r) (v : Fin S.N) :
    ‖R.experiment.row i x v‖ ≤ spike (f.residue i x) v * (2*K) :=
  norm_response_le (b := f.residue i) (R.word_bound hK i) x v

lemma pair_round_point (hδ : 0 ≤ δ) (hK : 0 ≤ K) (ha : ∀ n, ‖a n‖ ≤ K)
    (i j : S.P) (x : S.Sample r) :
    ‖(if i = j then 0 else pair (R.experiment.row i x) (R.experiment.row j x)) -
      (if i = j then 0 else pair (S.tile (lifted i.val a) x) (S.tile (lifted j.val a) x))‖ ≤
        3*K*δ * rowOverlap S.N (fun p : S.P => p.val) i j (f.residue i x) (f.residue j x) := by
  by_cases hij : i = j
  · simp [hij, rowOverlap]
  simp only [rowOverlap, ite_eq_right hij]
  refine row_pair_change hδ hK (R.row_distance i x) (R.row_distance j x) ?_ (R.row_norm hK j x)
  intro v
  rw [tile, ← f.response_raw]
  exact norm_response_le (b := f.residue i) (a := f.raw a i)
    (fun y t => by rw [Valid.raw, norm_neg]; exact ha _) x v

lemma overlap_average (hF : R.experiment.Hyp) :
    avg S.w (fun j => avg S.w (fun i => avg (S.prob r) (fun x =>
      rowOverlap S.N (fun p : S.P => p.val) i j (f.residue i x) (f.residue j x)))) ≤ 6 := by
  refine le_trans (le_trans (le_of_eq ?_) hF.model_hyp.first) ?_
  · refine avg_congr fun j => ?_
    rw [avg_swap]
    exact avg_congr fun x => avg_congr fun i => rowOverlap_symm S.N _ i j _ _
  · change Real.sqrt (2 * (9 + 2 * 3)) ≤ 6
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num

/-- The overlap average is bounded even when individual overlaps are large. -/
lemma pair_round (hF : R.experiment.Hyp) (hδ : 0 ≤ δ) (hK : 0 ≤ K) (ha : ∀ n, ‖a n‖ ≤ K) :
    ‖R.experiment.off - S.localOff r a‖ ≤ 18*K*δ := by
  have hb := mul_le_mul_of_nonneg_left (R.overlap_average hF)
    (by positivity : 0 ≤ 3*K*δ)
  refine le_trans ?_ (hb.trans_eq (by ring))
  change ‖cav S.w (fun j => cav S.w (fun i => cav (S.prob r) (fun x =>
    if i = j then 0 else pair (R.experiment.row i x) (R.experiment.row j x)))) - _‖ ≤ _
  rw [localOff, ← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg S.w_nonneg _).trans (avg_mono S.w_nonneg fun j => ?_)
  rw [← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg S.w_nonneg _).trans (avg_mono S.w_nonneg fun i => ?_)
  rw [← cav_sub, ← mul_avg]
  exact (norm_cav_le_avg f.prob_nonneg _).trans (avg_mono f.prob_nonneg
    (R.pair_round_point hδ hK ha i j))

end Rounded
end Chowla.Raise.Stage
end
end

-- Chowla.Raising.Conditional
/-! # Approximation of the conditional row mean

The conditional kernel gives a convex combination separately for each
residue progression. The same approximation is reused whenever the
conditioning label is the same.
-/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise
open Levels Levels.Harmonic Entropy Entropy.Row

lemma scaled_conditional {Ω : Type*} [Fintype Ω] {W : Waves} {K : ℝ}
    {w : Ω → ℝ} {u : Ω → Word} (hK : 0 ≤ K) (hw : ∀ x, 0 ≤ w x)
    (hu : ∀ x, W.Scaled K (u x)) :
    W.Scaled K (fun n => cav w (fun x => u x n) / ((∑ x, w x : ℝ) : ℂ)) := by
  have h : 0 ≤ ∑ x, w x := sum_nonneg fun x _ => hw x
  have h₁ : ∑ x, w x / ∑ y, w y ≤ 1 := by
    rw [← sum_div]
    rcases h.eq_or_lt with hz | hz
    · rw [← hz, div_zero]
      exact zero_le_one
    exact (div_self hz.ne').le
  have he : (fun n => cav w (fun x => u x n) / ((∑ x, w x : ℝ) : ℂ)) =
      (fun n => cav (fun x => w x / ∑ y, w y) (fun x => u x n)) := by
    funext n
    rw [cav, cav, Finset.sum_div]
    exact sum_congr rfl fun x _ => by rw [Complex.ofReal_div]; ring
  rw [he]
  exact scaled_average hK (fun x => div_nonneg (hw x) h) h₁ hu

namespace Stage.Rounded

variable {S : Stage} {r : ℝ} {W : Waves} {a : Word} {K δ D e : ℝ}
  {f : S.Frame r} (R : Rounded f W a K δ D)
  {J : Type*} [DecidableEq J] (G : S.Sample r → J)

lemma local_rows (hK : 0 ≤ K) (x : S.Sample r) :
    LocalRows W S.P S.N (2*K) (fun i => R.experiment.CRow G i x) := by
  intro i b
  let w := fun y => if G y = G x ∧ (f.residue i y).val = b.val then S.prob r y else 0
  have hw (y) : 0 ≤ w y := ite_nonneg (f.prob_nonneg y) le_rfl
  refine ⟨_, scaled_conditional (by positivity : 0 ≤ 2*K) hw (R.cost i), ?_⟩
  intro n hn
  change conditionalWord (S.prob r) G (f.residue i) (R.words i) x n = _
  have he : conditionalWeights (S.prob r) G (f.residue i) x n = w := by
    funext y
    simp only [conditionalWeights, hn, w]
  rw [conditionalWord, he]

/-- A word for each sample chosen as a function of the label. -/
structure Choice (e : ℝ) where
  u : S.Sample r → Word
  cost : ∀ x, W.Scaled (2*K) (u x)
  determined : ∀ x y, G x = G y → u x = u y
  error : ∀ x, energy ((fun n : Fin S.N => u x n.val) - R.experiment.C G x) ≤ (2*K*e)^2

lemma choose (hK : 0 < K) (happ : Approximation W S.P S.N e) :
    Nonempty (R.Choice G e) := by
  have h₁ (x : S.Sample r) :
      ∃ c : Word, W.Scaled (2*K) c ∧
        energy ((fun n : Fin S.N => c n.val) - R.experiment.C G x) ≤ (2*K*e)^2 :=
    happ (by positivity : 0 < 2*K) _ (R.local_rows G hK.le x)
  choose c hc he using h₁
  let rep := fun x => Set.rangeSplitting G (Set.rangeFactorization G x)
  have hrep (x) : G (rep x) = G x := Set.apply_rangeSplitting G _
  refine ⟨⟨fun x => c (rep x), fun _ => hc _, ?_, ?_⟩⟩
  · intro x y hxy
    exact congrArg c (congrArg (Set.rangeSplitting G)
      ((Set.rangeFactorization_eq_rangeFactorization_iff x y).mpr hxy))
  · intro x
    rw [← R.experiment.C_eq_of_eq (hrep x)]
    exact he _

variable {R G}

namespace Choice

variable (T : R.Choice G e)

/-- The assembled upper test. -/
def result : Word := S.assemble T.u

/-- The local test and its square in block coordinates. -/
def Z (x : S.Sample r) (v : Fin S.N) : ℂ := T.u x v.val

def Zsq (x : S.Sample r) (v : Fin S.N) : ℂ := ((‖T.Z x v‖ ^ 2 : ℝ) : ℂ)

lemma tile_result (x : S.Sample r) : S.tile T.result x = T.Z x := tile_assemble T.u x

lemma tile_squares (x : S.Sample r) : S.tile (squares T.result) x = T.Zsq x := by
  funext n
  change ((‖S.tile T.result x n‖ ^ 2 : ℝ) : ℂ) = _
  rw [T.tile_result]
  rfl

lemma window : InWindow S.Y (r+2*S.ξ) T.result := f.assemble_window T.u

lemma aligned (hW : Relative W) (hK : 0 ≤ K) : W.Aligned S.N (2*K) T.result :=
  assemble_aligned hW (by positivity) T.cost

lemma covered : S.Covered r T.result := assemble_covered T.u

lemma Z_bound (hK : 0 ≤ K) (x : S.Sample r) (v : Fin S.N) :
    ‖T.Z x v‖ ≤ 2*K := (T.cost x).bound (by positivity) v.val

lemma Zsq_bound (hK : 0 ≤ K) (x : S.Sample r) (v : Fin S.N) :
    ‖T.Zsq x v‖ ≤ (2*K)^2 := by
  rw [Zsq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.Z_bound hK x v) _

lemma Z_eq {x y : S.Sample r} (hxy : G x = G y) : T.Z x = T.Z y := by
  funext n
  exact congrFun (T.determined x y hxy) n.val

lemma Zsq_eq {x y : S.Sample r} (hxy : G x = G y) : T.Zsq x = T.Zsq y := by
  funext n
  rw [Zsq, Zsq, T.Z_eq hxy]

end Choice
end Stage.Rounded
end Chowla.Raise
end
end

-- Chowla.Raising.Local
/-! # Applying the row estimates at uniform block weights -/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise
open Levels Levels.Harmonic Entropy Entropy.Row

/-- A common bound for the three normalized block errors. -/
def localError (K δ e ε : ℝ) : ℝ := 256 * (K*δ + K^2 * (e + Real.sqrt ε))

lemma testFactor_two : testFactor 2 ≤ 4 := by
  have h₁ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h₂ : Real.sqrt (2*2) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  unfold testFactor
  linarith

lemma pairFactor_two : pairFactor 2 + 2 ≤ 50 := by
  have h₁ : Real.sqrt (2*(9+2*3)) ≤ 6 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h₂ : Real.sqrt (Real.sqrt (2*(9+2*3))) ≤ 3 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have h₃ : Real.sqrt (2*(9+2*3)*(2*2)) ≤ 11 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h₄ : Real.sqrt (2*2) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  unfold pairFactor
  linarith

lemma cav_distance {I : Type*} [Fintype I] {w : I → ℝ} {a b : I → ℂ} {T : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (h : ∀ i, ‖a i - b i‖ ≤ T) :
    ‖cav w a - cav w b‖ ≤ T := by
  rw [← cav_sub]
  exact norm_cav_le hw hw1 h

lemma three_errors {a b c d : ℂ} {E F G : ℝ}
    (h₁ : ‖a-b‖ ≤ E) (h₂ : ‖b-c‖ ≤ F) (h₃ : ‖c-d‖ ≤ G) :
    ‖a-d‖ ≤ E+F+G :=
  (norm_sub_le_norm_sub_add_norm_sub a c d).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub a b c).trans (add_le_add h₁ h₂)) h₃)

namespace Stage.Rounded.Choice

variable {S : Stage} {r : ℝ} {W : Waves} {a : Word} {K δ D e : ℝ}
  {f : S.Frame r} {R : Rounded f W a K δ D}
  {J : Type*} [DecidableEq J] {G : S.Sample r → J}

lemma mean_bound (hc : R.experiment.Conditioned G) (x : S.Sample r) (v : Fin S.N) :
    ‖R.experiment.C G x v‖ ≤ 2*K :=
  norm_cav_le S.w_nonneg f.weight_sum (fun i => hc.row_bound i x v)

variable (T : R.Choice G e)

/-- Three averages before the common harmonic mass is restored. -/
def power : ℂ := cav (S.prob r) fun x => (energy (T.Z x) : ℂ)

def adj : ℂ := cav (S.prob r) fun x => pair (S.tile (transport S.P a) x) (T.Z x)

def marked : ℂ := cav (S.prob r) fun x => pair (R.experiment.ν x - 1) (T.Zsq x)

lemma local_power (hF : R.experiment.Hyp) (hc : R.experiment.Conditioned G)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (he : 0 ≤ e) (ha : ∀ n, ‖a n‖ ≤ K) :
    ‖T.power - S.localOff r a‖ ≤ localError K δ e (S.infoError D) := by
  have h₁ : ‖T.power - (avg (S.prob r) (fun x => energy (R.experiment.C G x)) : ℂ)‖ ≤
      2 * (2*K*e * (2*K)) := by
    rw [← cav_ofReal]
    exact cav_distance f.prob_nonneg f.prob_sum fun x =>
      energy_distance f.Npos (by positivity : 0 ≤ 2*K*e) (by positivity : 0 ≤ 2*K)
        (T.error x) (T.Z_bound hK x) (mean_bound hc x)
  have h₂ := hc.energy_bound
  rw [R.epsilon] at h₂
  change ‖(avg (S.prob r) (fun x => energy (R.experiment.C G x)) : ℂ) - R.experiment.off‖ ≤
    (2*K)^2 * ((pairFactor 2 + 2) * Real.sqrt (S.infoError D)) at h₂
  refine (three_errors h₁ h₂ (R.pair_round hF hδ hK ha)).trans ?_
  unfold localError
  have hfac := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pairFactor_two
    (Real.sqrt_nonneg (S.infoError D))) (sq_nonneg (2*K))
  linarith only [hfac, mul_nonneg hK hδ, mul_nonneg (sq_nonneg K) he,
    mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg (S.infoError D))]

lemma local_adj (hF : R.experiment.Hyp) (hc : R.experiment.Conditioned G)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (he : 0 ≤ e) :
    ‖T.adj - T.power‖ ≤ localError K δ e (S.infoError D) := by
  have h₁ : ‖T.adj - cav (S.prob r) (fun x => pair (R.experiment.B x) (T.Z x))‖ ≤
      3 * (δ*(2*K)) := by
    rw [norm_sub_rev]
    refine cav_distance f.prob_nonneg f.prob_sum fun x => ?_
    rw [← pair_sub]
    exact R.test_round hδ (by positivity : 0 ≤ 2*K) x (T.Z_bound hK x)
  have h₂ := hc.test T.Z (2*K) (by positivity) (T.Z_bound hK)
    (hF.entropy_of_label_test (fun _ _ => T.Z_eq))
  simp only [pair_sub, cav_sub, R.epsilon] at h₂
  change ‖cav (S.prob r) (fun x => pair (R.experiment.B x) (T.Z x)) -
    cav (S.prob r) (fun x => pair (R.experiment.C G x) (T.Z x))‖ ≤
      3 * (2*K * (2*K)) * (testFactor 2 * Real.sqrt (S.infoError D)) at h₂
  have h₃ : ‖cav (S.prob r) (fun x => pair (R.experiment.C G x) (T.Z x)) - T.power‖ ≤
      2*K*e * (2*K) := by
    rw [norm_sub_rev]
    refine cav_distance f.prob_nonneg f.prob_sum fun x => ?_
    rw [← pair_self]
    exact pair_distance_left f.Npos (by positivity : 0 ≤ 2*K*e) (by positivity : 0 ≤ 2*K)
      (T.error x) (T.Z_bound hK x)
  refine (three_errors h₁ h₂ h₃).trans ?_
  unfold localError
  have hfac := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right testFactor_two
    (Real.sqrt_nonneg (S.infoError D))) (sq_nonneg K)
  linarith only [hfac, mul_nonneg hK hδ, mul_nonneg (sq_nonneg K) he,
    mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg (S.infoError D))]

lemma local_mark (hF : R.experiment.Hyp) (hc : R.experiment.Conditioned G)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (he : 0 ≤ e) :
    ‖T.marked‖ ≤ localError K δ e (S.infoError D) := by
  have hm := hc.mark T.Zsq ((2*K)^2) (sq_nonneg _) (T.Zsq_bound hK)
    (hF.entropy_of_label_test (fun _ _ => T.Zsq_eq))
  rw [R.epsilon] at hm
  change ‖T.marked‖ ≤ 3 * (2*K)^2 * (testFactor 2 * Real.sqrt (S.infoError D)) at hm
  refine hm.trans ?_
  unfold localError
  have hfac := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right testFactor_two
    (Real.sqrt_nonneg (S.infoError D))) (sq_nonneg K)
  linarith only [hfac, mul_nonneg hK hδ, mul_nonneg (sq_nonneg K) he,
    mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg (S.infoError D))]

end Stage.Rounded.Choice
end Chowla.Raise
end
end

-- Chowla.Raising.Restore
/-! # Restoring the harmonic mass in the four block calculations -/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise.Stage
open Levels Levels.Harmonic Levels.Band Entropy Entropy.Row

variable {S : Stage} {W : Waves} {a : Word} {r K δ D e : ℝ} {f : S.Frame r}

/-- Uniform bound for the reciprocal-weight error per unit of sampled mass. -/
def gridError (S : Stage) (K : ℝ) : ℝ := S.drift * (16 * (S.B:ℝ)^2 * K^2)

lemma Valid.grid_nonneg (h : S.Valid) (K : ℝ) : 0 ≤ S.gridError K :=
  mul_nonneg h.drift_pos.le (by positivity)

lemma Frame.restore_off (f : S.Frame r) (ha : InWindow S.X r a) (hb : ∀ n, ‖a n‖ ≤ K) :
    ‖S.off a - (S.total r:ℂ) * S.localOff r a‖ ≤ S.total r * S.gridError K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hb 0)
  rw [off, localOff, ← mul_cav]
  refine cav_distance S.w_nonneg f.weight_sum fun j => ?_
  rw [← mul_cav]
  refine cav_distance S.w_nonneg f.weight_sum fun i => ?_
  by_cases hij : i = j
  · simp only [hij, ite_true, cav_const f.prob_sum, mul_zero, sub_zero, norm_zero]
    exact mul_nonneg f.total_pos.le (f.grid_nonneg _)
  simp only [ite_eq_right hij]
  refine f.freeze_ip (a := lifted i.val a) (b := lifted j.val a)
    (T := 16 * (S.B:ℝ)^2 * K^2) ?_ ?_
  · exact fun n hn _ => f.covers_window (f.lifted_cover ha i) n hn
  intro x v
  refine (mul_le_mul (f.lifted_bound hb i _) (f.lifted_bound hb j _)
    (norm_nonneg _) (by positivity)).trans ?_
  linarith only [mul_nonneg (sq_nonneg (S.B:ℝ)) (sq_nonneg K)]

namespace Rounded.Choice

variable {R : Rounded f W a K δ D} {J : Type*} [DecidableEq J] {G : S.Sample r → J}
  (T : R.Choice G e)

lemma restore_power (hK : 0 ≤ K) :
    ‖((size T.result ^ 2 : ℝ) : ℂ) - (S.total r:ℂ) * T.power‖ ≤
      S.total r * S.gridError K := by
  have hB : (1:ℝ) ≤ S.B := by exact_mod_cast f.base
  have hb (x : S.Sample r) (v : Fin S.N) :
      ‖T.result (S.point x v)‖ * ‖T.result (S.point x v)‖ ≤ 16 * (S.B:ℝ)^2 * K^2 := by
    change ‖S.tile T.result x v‖ * ‖S.tile T.result x v‖ ≤ _
    rw [T.tile_result, ← sq]
    refine (pow_le_pow_left₀ (norm_nonneg _) (T.Z_bound hK x v) 2).trans ?_
    have ht := le_mul_of_one_le_left (sq_nonneg K) (one_le_pow₀ hB (n := 2))
    linarith only [ht, sq_nonneg K]
  have hp := f.freeze_ip (a := T.result) (b := T.result) (fun n hn _ => T.covered n hn) hb
  change ‖ip T.result T.result - S.blockIntegral (fun x : S.Sample r =>
    pair (S.tile T.result x) (S.tile T.result x))‖ ≤ _ at hp
  simpa only [ip_self, blockIntegral, T.tile_result, pair_self, power, gridError] using hp

lemma restore_adj (hK : 0 ≤ K) (hb : ∀ n, ‖a n‖ ≤ K) :
    ‖ip a (U S.P T.result) - (S.total r:ℂ) * T.adj‖ ≤ S.total r * S.gridError K := by
  have hB : (1:ℝ) ≤ S.B := by exact_mod_cast f.base
  have ht (x : S.Sample r) (v : Fin S.N) :
      ‖transport S.P a (S.point x v)‖ * ‖T.result (S.point x v)‖ ≤
        16 * (S.B:ℝ)^2 * K^2 := by
    change _ * ‖S.tile T.result x v‖ ≤ _
    rw [T.tile_result]
    refine (mul_le_mul (f.transport_bound hb _) (T.Z_bound hK x v)
      (norm_nonneg _) (by positivity)).trans ?_
    have h₁ := le_mul_of_one_le_right (Nat.cast_nonneg S.B : (0:ℝ) ≤ S.B) hB
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg K),
      mul_nonneg (Nat.cast_nonneg S.B : (0:ℝ) ≤ S.B) (sq_nonneg K)]
  have hp := f.freeze_ip (a := transport S.P a) (b := T.result)
    (fun n _ hn => T.covered n hn) ht
  change ‖ip (transport S.P a) T.result - S.blockIntegral (fun x : S.Sample r =>
    pair (S.tile (transport S.P a) x) (S.tile T.result x))‖ ≤ _ at hp
  simpa only [ip_transport f.prime T.window.finite, blockIntegral, T.tile_result, adj,
    gridError] using hp

lemma restore_mark (hK : 0 ≤ K) :
    ‖ip (fun n => (mark S.P n:ℂ) - 1) (squares T.result) - (S.total r:ℂ) * T.marked‖ ≤
      S.total r * S.gridError K := by
  let m : Word := fun n => (mark S.P n:ℂ) - 1
  have hm (x : S.Sample r) : S.tile m x = R.experiment.ν x - 1 := by
    funext v
    rw [Pi.sub_apply, R.mark_eq]
    rfl
  have hB : (1:ℝ) ≤ S.B := by exact_mod_cast f.base
  have ht (x : S.Sample r) (v : Fin S.N) :
      ‖m (S.point x v)‖ * ‖squares T.result (S.point x v)‖ ≤ 16 * (S.B:ℝ)^2 * K^2 := by
    change _ * ‖S.tile (squares T.result) x v‖ ≤ _
    rw [T.tile_squares]
    refine (mul_le_mul (f.mark_bound _) (T.Zsq_bound hK x v)
      (norm_nonneg _) (by positivity)).trans ?_
    have h₁ := le_mul_of_one_le_right (Nat.cast_nonneg S.B : (0:ℝ) ≤ S.B) hB
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg K),
      mul_nonneg (Nat.cast_nonneg S.B : (0:ℝ) ≤ S.B) (sq_nonneg K)]
  have hp := f.freeze_ip (a := m) (b := squares T.result)
    (fun n _ hn => T.covered n (fun hz => hn (by simp [squares,hz]))) ht
  change ‖ip m (squares T.result) - S.blockIntegral (fun x : S.Sample r =>
      pair (S.tile m x) (S.tile (squares T.result) x))‖ ≤ _ at hp
  simp only [blockIntegral, hm, T.tile_squares] at hp
  exact hp

end Rounded.Choice
end Chowla.Raise.Stage
end
end

-- Chowla.Raising.Finish
/-! # Combining the three errors in the raising estimate -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Raise
open Levels Levels.Harmonic Levels.Band Entropy Entropy.Row

private lemma restore_two {M G L : ℝ} {a b u v : ℂ} (hM : 0 ≤ M)
    (ha : ‖a - M * u‖ ≤ M * G) (hb : ‖b - M * v‖ ≤ M * G) (h : ‖u-v‖ ≤ L) :
    ‖a-b‖ ≤ M * (2*G+L) := by
  have h' : ‖M * u - M * v‖ ≤ M * L := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_left h hM
  rw [norm_sub_rev] at hb
  exact (three_errors ha h' hb).trans_eq (by ring)

namespace Stage

variable {S : Stage} {W : Waves} {a c : Word} {r K δ D e E : ℝ} {f : S.Frame r}

/-- Price of one comparison after restoring the harmonic mass, including
the omitted lower diagonal. -/
def price (S : Stage) (K δ D e : ℝ) : ℝ :=
  512 * (2 * S.gridError K + localError K δ e (S.infoError D)) + 2 / S.P.card * (64 * K^2)

/-- Bounds relative to the norm of the constructed word. -/
structure Comparison (S : Stage) (a c : Word) (E : ℝ) : Prop where
  power : |size c ^ 2 - size (U S.P a) ^ 2| ≤ E
  adj : ‖ip a (U S.P c) - ((size c ^ 2 : ℝ) : ℂ)‖ ≤ E
  lower : size (U S.P c)^2 ≤ size c ^ 2 + E

lemma Comparison.combined (h : S.Comparison a c E) :
    |size c ^ 2 - size (U S.P a) ^ 2| +
    ‖ip a (U S.P c) - ((size (U S.P a) ^ 2 : ℝ) : ℂ)‖ +
    max 0 (size (U S.P c) ^ 2 - size (U S.P a) ^ 2) ≤ 5 * E := by
  have hp : ‖((size c ^ 2 : ℝ) : ℂ) - ((size (U S.P a) ^ 2 : ℝ) : ℂ)‖ ≤ E := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact h.power
  have ha := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h.adj hp)
  have he : 0 ≤ E := (abs_nonneg _).trans h.power
  have hm : max 0 (size (U S.P c) ^ 2 - size (U S.P a) ^ 2) ≤ 2 * E := by
    refine max_le (by positivity) ?_
    linarith [h.lower, (abs_le.mp h.power).2]
  linarith only [ha, hm, h.power]

namespace Rounded.Choice

variable {R : Rounded f W a K δ D} {J : Type*} [DecidableEq J] {G : S.Sample r → J}
  (T : R.Choice G e)

/-- The price is uniform in the support radius and the selected words. -/
lemma comparison (hF : R.experiment.Hyp) (hc : R.experiment.Conditioned G)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (ha : InWindow S.X r a) (hb : ∀ n, ‖a n‖ ≤ K) :
    S.Comparison a T.result (S.price K δ D e) := by
  let L := localError K δ e (S.infoError D)
  have hl : 0 ≤ L := by unfold L localError; positivity
  have hg := f.grid_nonneg K
  have hm : S.total r * (2*S.gridError K + L) ≤ 512 * (2*S.gridError K + L) :=
    mul_le_mul_of_nonneg_right f.total_le (by positivity)
  have hd : 512 * (2*S.gridError K + L) ≤ S.price K δ D e :=
    le_add_of_nonneg_right (by positivity)
  constructor
  · have hn := restore_two f.total_pos.le (T.restore_power hK) (f.restore_off ha hb)
      (T.local_power hF hc hK hδ he hb)
    have hq := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (hn.trans hm) (f.off_error ha hb))
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hq
    exact hq
  · exact (restore_two f.total_pos.le (T.restore_adj hK hb) (T.restore_power hK)
      (T.local_adj hF hc hK hδ he)).trans (hm.trans hd)
  · have h₀ : ‖(0:ℂ) - S.total r * (0:ℂ)‖ ≤ S.total r * S.gridError K := by
      rw [mul_zero, sub_zero, norm_zero]
      exact mul_nonneg f.total_pos.le hg
    have hn := restore_two f.total_pos.le (T.restore_mark hK) h₀
      (show ‖T.marked - 0‖ ≤ L by rw [sub_zero]; exact T.local_mark hF hc hK hδ he)
    rw [sub_zero] at hn
    exact (f.lower_size_bound T.window.finite).trans (add_le_add le_rfl (hn.trans (hm.trans hd)))

end Rounded.Choice

/-- Finite raising with a given dictionary of rounded lower rows. -/
theorem Frame.raise_from_dictionary (f : S.Frame r) (hW : Relative W)
    (hK : 0 < K) (hδ : 0 ≤ δ) (he : 0 ≤ e) (hD : 1 ≤ S.messageCap D)
    (hi : S.infoError (S.messageCap D) ≤ 1)
    (hnet : HullNet W S.h (2*K) δ D) (happ : Approximation W S.P S.N e)
    (ha : InWindow S.X r a) (hcost : W.Aligned S.h K a) :
    ∃ c : Word, InWindow S.Y (r+2*S.ξ) c ∧ W.Aligned S.N (2*K) c ∧
      S.Comparison a c (S.price K δ (S.messageCap D) e) := by
  obtain ⟨R⟩ := f.rounded hW hcost hnet
  have hF := R.hypotheses hK.le hD hi
  obtain ⟨G,hG⟩ := hF.exists_conditioned
  obtain ⟨T⟩ := R.choose G hK happ
  exact ⟨T.result, T.window, T.aligned hW hK.le,
    T.comparison hF hG hK.le hδ he ha (hcost.bound f.length)⟩

end Stage
end Chowla.Raise
end
end
