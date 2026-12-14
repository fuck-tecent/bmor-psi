import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.TeichmullerLift
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.MomentZeta
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.NuclearSpectral
import Conjectures.Goldbach.TgfqtShort.Progressions

/-
Integral zeta series and a quantitative determinant argument.

A bounded Bezout identity expresses the weight by point counts, hence gives
integral zeta coefficients. Double convolution bounds the p-adic size of each
Hankel determinant. Comparison with its real size forces vanishing and bounds
the degrees of a rational expression for the zeta series.
-/

noncomputable section
namespace TgfqtShortProof

section
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical ComplexConjugate
section

variable {K : Type} [Field K]

theorem monic_reduce {f u : K[X]} (hf : f.Monic) (hu : u.Monic) :
    ∃ c d v : K[X], c.Monic ∧ d.Monic ∧ v.Monic ∧ f = d*c ∧ u = v*c ∧ IsCoprime v d := by
  let e := GCDMonoid.gcd u f
  let c := normalize e
  have h1 : c ∣ f := normalize_dvd_iff.mpr (GCDMonoid.gcd_dvd_right _ _)
  have h2 : c ∣ u := normalize_dvd_iff.mpr (GCDMonoid.gcd_dvd_left _ _)
  have hc : c.Monic := monic_normalize (ne_zero_of_dvd_ne_zero hf.ne_zero
    (GCDMonoid.gcd_dvd_right _ _))
  obtain ⟨d, hd⟩ := h1
  obtain ⟨v, hv⟩ := h2
  have hv' := hc.of_mul_monic_left (hv ▸ hu)
  have hd' := hc.of_mul_monic_left (hd ▸ hf)
  refine ⟨c, d, v, hc, hd', hv', hd.trans (mul_comm _ _), hv.trans (mul_comm _ _), ?_⟩
  apply isRelPrime_iff_isCoprime.mp
  intro z hz hz'
  have ht : c*z ∣ c := by
    apply dvd_normalize_iff.mpr
    exact GCDMonoid.dvd_gcd (hv.symm ▸ mul_dvd_mul_left c hz) (hd.symm ▸ mul_dvd_mul_left c hz')
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hc.ne_zero).mp (by rwa [mul_one]))

theorem fraction_unique {d e v w : K[X]} (hd : d.Monic) (he : e.Monic)
    (hv : IsCoprime v d) (hw : IsCoprime w e) (h : v*e = w*d) : d = e ∧ v = w := by
  have ht : d ∣ e := hv.symm.dvd_of_dvd_mul_left (h.symm ▸ dvd_mul_left d w)
  have hs : e ∣ d := hw.symm.dvd_of_dvd_mul_left (h ▸ dvd_mul_left e v)
  have hh := eq_of_monic_of_associated hd he (associated_of_dvd_dvd ht hs)
  exact ⟨hh, mul_right_cancel₀ he.ne_zero (by rwa [hh] at h)⟩

variable [Fintype K] [DecidableEq K] {f d v : K[X]}

def denominators (f : K[X]) : Finset K[X] :=
  (low (f.natDegree+1)).filter fun d => d.Monic ∧ 1 ≤ d.natDegree ∧ d ∣ f

def numerators (f : K[X]) : Finset K[X] :=
  (low f.natDegree).filter fun v => v.Monic

def reduced (f : K[X]) : Finset K[X] :=
  (numerators f).filter fun v => IsCoprime v f

theorem denom_iff (hf : f.Monic) : d ∈ denominators f ↔ d.Monic ∧ 1 ≤ d.natDegree ∧ d ∣ f := by
  rw [denominators, Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  rw [mem_low_iff_degree_lt, degree_eq_natDegree h.1.ne_zero]
  exact_mod_cast Nat.lt_succ_of_le (natDegree_le_of_dvd h.2.2 hf.ne_zero)

theorem num_iff : v ∈ numerators f ↔ v.Monic ∧ v.natDegree < f.natDegree := by
  rw [numerators, Finset.mem_filter, mem_low_iff_degree_lt, and_comm]
  refine and_congr_right fun hv => ?_
  rw [degree_eq_natDegree hv.ne_zero]
  norm_cast

theorem reduced_iff : v ∈ reduced f ↔
    (v.Monic ∧ v.natDegree < f.natDegree) ∧ IsCoprime v f := by
  rw [reduced, Finset.mem_filter, num_iff]

theorem fraction_entry (hf : f.Monic) (hd : d ∈ denominators f) (hv : v ∈ reduced d) :
    (v * (f / d)) ∈ numerators f ∧ v * f = v * (f / d) * d ∧
    f.natDegree - (v * (f / d)).natDegree = d.natDegree - v.natDegree := by
  obtain ⟨hd, _, hdvd⟩ := (denom_iff hf).mp hd
  obtain ⟨⟨hv, hdeg⟩, _⟩ := reduced_iff.mp hv
  have he := EuclideanDomain.mul_div_cancel' hd.ne_zero hdvd
  have hc := hd.of_mul_monic_left (he.symm ▸ hf)
  have h := congrArg natDegree he
  rw [natDegree_mul hd.ne_zero hc.ne_zero] at h
  rw [num_iff, natDegree_mul hv.ne_zero hc.ne_zero]
  exact ⟨⟨hv.mul hc, by omega⟩, by rw [mul_assoc, mul_comm (f/d), he], by omega⟩

theorem fraction_sum (hf : f.Monic) (w : ℕ → ℝ) :
    (∑ d ∈ denominators f, ∑ v ∈ reduced d, w (d.natDegree - v.natDegree)) =
      ∑ u ∈ numerators f, w (f.natDegree - u.natDegree) := by
  rw [Finset.sum_sigma' (σ:=fun _ => K[X])]
  refine Finset.sum_bij (fun x _ => x.snd * (f / x.fst)) ?_ ?_ ?_ ?_
  · intro x hx
    exact (fraction_entry hf (Finset.mem_sigma.mp hx).1 (Finset.mem_sigma.mp hx).2).1
  · rintro ⟨d,v⟩ hx ⟨e,y⟩ hy h
    obtain ⟨hd, hv⟩ := Finset.mem_sigma.mp hx
    obtain ⟨he, hy⟩ := Finset.mem_sigma.mp hy
    have h1 : v*f = v*(f/d)*d := (fraction_entry hf hd hv).2.1
    have h2 : y*f = y*(f/e)*e := (fraction_entry hf he hy).2.1
    change v*(f/d) = y*(f/e) at h
    have ht : v*e = y*d := by
      apply mul_right_cancel₀ hf.ne_zero
      rw [mul_right_comm v, mul_right_comm y, h1, h2, h, mul_right_comm]
    obtain ⟨rfl, rfl⟩ := fraction_unique ((denom_iff hf).mp hd).1 ((denom_iff hf).mp he).1
      (reduced_iff.mp hv).2 (reduced_iff.mp hy).2 ht
    rfl
  · intro u hu
    obtain ⟨hu, hh⟩ := num_iff.mp hu
    obtain ⟨c,d,v,hc,hd,hv,he,he',hr⟩ := monic_reduce hf hu
    rw [he, he', natDegree_mul hd.ne_zero hc.ne_zero, natDegree_mul hv.ne_zero hc.ne_zero] at hh
    refine ⟨⟨d,v⟩, Finset.mem_sigma.mpr ⟨(denom_iff hf).mpr ⟨hd, (by omega : 1 ≤ d.natDegree), c, he⟩,
      reduced_iff.mpr ⟨⟨hv, (by omega : v.natDegree < d.natDegree)⟩,hr⟩⟩, ?_⟩
    have hf' := EuclideanDomain.mul_div_cancel' hd.ne_zero (show d ∣ f from ⟨c, he⟩)
    exact (congrArg (v * ·) (mul_left_cancel₀ hd.ne_zero (hf'.trans he))).trans he'.symm
  · intro x hx
    exact congrArg w (fraction_entry hf (Finset.mem_sigma.mp hx).1 (Finset.mem_sigma.mp hx).2).2.2.symm

end

section

def unitWeight (q : ℝ) (r : ℕ) : ℝ :=
  q - (q - 1) * (r:ℝ)

theorem unit_telescoping (q : ℝ) (n : ℕ) :
    (∑ k ∈ range n, q^k * unitWeight q (n-k)) = (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, pow_succ, mul_right_comm (q^_) q,
      ← Finset.sum_mul, ih, pow_zero, one_mul, Nat.sub_zero]
    unfold unitWeight
    push_cast
    ring

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {f : K[X]}

theorem numerator_weight (f : K[X]) :
    (∑ u ∈ numerators f, unitWeight (Fintype.card K) (f.natDegree-u.natDegree)) =
      (f.natDegree : ℝ) := by
  have hs (u : K[X]) (hu : u ∈ numerators f) : u.natDegree ∈ range f.natDegree :=
    Finset.mem_range.mpr (num_iff.mp hu).2
  rw [← Finset.sum_fiberwise_of_maps_to hs, ← unit_telescoping (Fintype.card K) f.natDegree]
  refine Finset.sum_congr rfl fun k hk => ?_
  have ht : ((numerators f).filter fun u => u.natDegree = k) = mon k := by
    ext u
    rw [Finset.mem_filter, num_iff, mem_mon_iff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1,h.2.symm ▸ Finset.mem_range.mp hk⟩,h.2⟩⟩
  rw [ht]
  calc
    _ = ∑ _u ∈ mon (F:=K) k, unitWeight (Fintype.card K) (f.natDegree-k) :=
      Finset.sum_congr rfl fun u hu => by rw [(mem_mon_iff.mp hu).2]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_mon, Nat.cast_pow]

theorem sum_divisors (hf : f.Monic) :
    (∑ d ∈ denominators f, Λ d) = (f.natDegree : ℝ) := by
  have hs (d : K[X]) (hd : d ∈ denominators f) : d.natDegree ∈ Finset.Icc 1 f.natDegree := by
    obtain ⟨_, hpos, hdiv⟩ := (denom_iff hf).mp hd
    exact Finset.mem_Icc.mpr ⟨hpos, natDegree_le_of_dvd hdiv hf.ne_zero⟩
  rw [← Finset.sum_fiberwise_of_maps_to hs, ← sum_lambda_monic_divisors hf]
  refine Finset.sum_congr rfl fun k hk => ?_
  have ht : ((denominators f).filter fun d => d.natDegree = k) =
      sel (mon (F:=K) k) (fun d => d ∣ f) := by
    ext d
    rw [Finset.mem_filter, denom_iff hf, mem_sel, mem_mon_iff]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2.2⟩,
      fun h => ⟨⟨h.1.1,h.1.2.symm ▸ (Finset.mem_Icc.mp hk).1,h.2⟩,h.1.2⟩⟩
  rw [ht]

def unitSum (f : K[X]) : ℝ :=
  ∑ v ∈ reduced f, unitWeight (Fintype.card K) (f.natDegree - v.natDegree)

theorem unit_lambda (hf : f.Monic) : unitSum f = Λ f := by
  induction f using (measure (natDegree (R:=K))).wf.induction with
  | _ f ih =>
    by_cases hz : f.natDegree = 0
    · have he : reduced f = ∅ := Finset.eq_empty_of_forall_notMem fun u hu => by
        have ht := (reduced_iff.mp hu).1.2
        omega
      rw [unitSum, he, Finset.sum_empty]
      obtain ⟨hl,hr⟩ := weight_range hf
      rw [hz, Nat.cast_zero] at hr
      exact le_antisymm hl hr
    have he : (∑ d ∈ denominators f, unitSum d) = ∑ d ∈ denominators f, Λ d := by
      rw [sum_divisors hf, ← numerator_weight f, ← fraction_sum hf]
      rfl
    have hf' := (denom_iff hf).mpr ⟨hf, Nat.pos_of_ne_zero hz, dvd_refl f⟩
    rw [← Finset.add_sum_erase _ _ hf', ← Finset.add_sum_erase _ Λ hf'] at he
    have hr : (∑ d ∈ (denominators f).erase f, unitSum d) =
        ∑ d ∈ (denominators f).erase f, Λ d := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hn := (Finset.mem_erase.mp hd).1
      obtain ⟨hd, _, hdiv⟩ := (denom_iff hf).mp (Finset.mem_erase.mp hd).2
      have hlt : d.natDegree < f.natDegree := by
        by_contra! hc
        exact hn (eq_of_monic_of_dvd_of_natDegree_le hd hf hdiv hc).symm
      exact ih d hlt hd
    rw [hr] at he
    exact add_right_cancel he

end

section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def coprimeMonic (f : K[X]) (k : ℕ) : Finset K[X] :=
  (mon k).filter fun v => IsCoprime v f

def unitPair (n : ℕ) (g a : K[X]) (k : ℕ) : Finset (K[X] × K[X]) :=
  ((progression n g a) ×ˢ (mon k)).filter fun z => IsCoprime z.2 z.1

theorem reduced_by_degree {f : K[X]} (hf : f.Monic) :
    Λ f = ∑ k ∈ range f.natDegree, unitWeight (Fintype.card K) (f.natDegree-k) *
      ((coprimeMonic f k).card : ℝ) := by
  have ht (v : K[X]) (hv : v ∈ reduced f) : v.natDegree ∈ range f.natDegree :=
    Finset.mem_range.mpr (reduced_iff.mp hv).1.2
  rw [← unit_lambda hf, unitSum, ← Finset.sum_fiberwise_of_maps_to ht]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hs : ((reduced f).filter fun v => v.natDegree = k) = coprimeMonic f k := by
    ext v
    rw [Finset.mem_filter, reduced_iff, coprimeMonic, Finset.mem_filter, mem_mon_iff]
    exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩,h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1, h.1.2.symm ▸ Finset.mem_range.mp hk⟩,h.2⟩,h.1.2⟩⟩
  rw [hs]
  calc
    _ = ∑ _v ∈ coprimeMonic f k, unitWeight (Fintype.card K) (f.natDegree-k) :=
      Finset.sum_congr rfl fun v hv => by rw [(mem_mon_iff.mp (Finset.mem_filter.mp hv).1).2]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem unitPair_count (n : ℕ) (g a : K[X]) (k : ℕ) :
    ((unitPair n g a k).card : ℝ) =
      ∑ f ∈ progression n g a, ((coprimeMonic f k).card : ℝ) := by
  simp only [unitPair, coprimeMonic, ← Finset.sum_boole, Finset.sum_product]

theorem ap_unitPair (n : ℕ) (g a : K[X]) :
    ap n g a = ∑ k ∈ range n, unitWeight (Fintype.card K) (n-k) *
      ((unitPair n g a k).card : ℝ) := by
  simp only [unitPair_count, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (s₁:=progression n g a) rfl fun f hf => ?_
  obtain ⟨⟨hm, hd⟩, _⟩ := mem_progression.mp hf
  rw [reduced_by_degree hm, hd]

end

/- Encode coprimality by a unique inverse with degree constraints. -/

section

variable {K : Type} [Field K] {u f v w z : K[X]}

theorem bounded_inverse {n k : ℕ} (hn : 1 ≤ n) (hf : f.Monic) (hd : f.natDegree = n)
    (hu : u.Monic) (he : u.natDegree = k) (hc : IsCoprime u f) :
    ∃ v w : K[X], v.degree < (n : WithBot ℕ) ∧ w.degree < (k : WithBot ℕ) ∧ u*v - f*w = 1 := by
  obtain ⟨b,c,heq⟩ := hc
  let v := b % f
  let w := -c-u*(b/f)
  have hv : v.degree < (n : WithBot ℕ) :=
    (degree_mod_lt b hf.ne_zero).trans_eq ((degree_eq_natDegree hf.ne_zero).trans (by rw [hd]))
  have hw : u*v - f*w = 1 := by
    unfold v w
    linear_combination heq + u * (EuclideanDomain.div_add_mod b f)
  refine ⟨v,w,hv,?_,hw⟩
  by_cases hz : w = 0
  · simp [hz]
  have hb : (u*v - 1).degree < ((n+k:ℕ) : WithBot ℕ) := by
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_mul, degree_eq_natDegree hu.ne_zero, he, Nat.add_comm, Nat.cast_add]
      exact WithBot.add_lt_add_left (by simp) hv
    · rw [degree_one]
      exact_mod_cast (show 0 < n+k by omega)
  rw [show u*v - 1 = f*w by linear_combination hw, degree_mul, degree_eq_natDegree hf.ne_zero,
    hd, Nat.cast_add] at hb
  exact lt_of_add_lt_add_left hb

theorem inverse_unique (hf : f.Monic) (hc : IsCoprime u f)
    (hv : v.degree < f.degree) (hz : z.degree < f.degree)
    {b c : K[X]} (h1 : u*v - f*b = 1) (h2 : u*z - f*c = 1) :
    v = z ∧ b = c := by
  have h : f ∣ v-z :=
    hc.symm.dvd_of_dvd_mul_left ⟨b-c, by linear_combination h1 - h2⟩
  have hvz : v = z := by
    by_contra hn
    exact (not_lt.mpr (degree_le_of_dvd h (sub_ne_zero.mpr hn)))
      ((degree_sub_le _ _).trans_lt (max_lt hv hz))
  subst z
  exact ⟨rfl, mul_left_cancel₀ hf.ne_zero (by linear_combination h2 - h1)⟩

variable [Fintype K] [DecidableEq K]

def bezoutFiber (n k : ℕ) (f u : K[X]) : Finset (K[X] × K[X]) :=
  ((low n) ×ˢ (low k)).filter fun y => u*y.1 - f*y.2 = 1

theorem bezout_count {n k : ℕ} (hn : 1 ≤ n)
    (hf : f.Monic) (hd : f.natDegree = n) (hu : u.Monic) (he : u.natDegree = k) :
    (bezoutFiber n k f u).card = if IsCoprime u f then 1 else 0 := by
  split
  · rename_i hc
    obtain ⟨v, w, hv, hw, h1⟩ := bounded_inverse hn hf hd hu he hc
    apply Finset.card_eq_one.mpr
    refine ⟨(v,w), ?_⟩
    ext ⟨z,b⟩
    simp only [bezoutFiber, Finset.mem_filter, Finset.mem_product, mem_low_iff_degree_lt,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hz, _⟩, h2⟩
      exact inverse_unique hf hc (by rwa [degree_eq_natDegree hf.ne_zero, hd])
        (by rwa [degree_eq_natDegree hf.ne_zero, hd]) h2 h1
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨hv,hw⟩,h1⟩
  · rename_i hn'
    apply Finset.card_eq_zero.mpr
    refine Finset.eq_empty_of_forall_notMem fun y hy => hn' ⟨y.1, -y.2, ?_⟩
    linear_combination (Finset.mem_filter.mp hy).2

def quadraticCount (n k : ℕ) (g a : K[X]) : ℕ :=
  ∑ f ∈ progression n g a, ∑ u ∈ mon k, (bezoutFiber n k f u).card

theorem pair_quadratic {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (g a : K[X]) :
    ((unitPair n g a k).card : ℝ) = (quadraticCount n k g a : ℝ) := by
  rw [unitPair_count, quadraticCount, Nat.cast_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  obtain ⟨⟨hm, hd⟩, _⟩ := mem_progression.mp hf
  rw [coprimeMonic, ← Finset.sum_boole, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨hu,he⟩ := mem_mon_iff.mp hu
  rw [bezout_count hn hm hd hu he]
  split <;> simp_all

theorem sum_translate {V : Type} [AddCommMonoid V] (W : K[X] → V) {m d : ℕ} {g a : K[X]} (hg : g.Monic) (heg : g.natDegree = m)
    (ha : a.natDegree < m) :
    (progression (m+d) g a).sum W = ∑ h ∈ mon d, W (g*h+a) := by
  let t : K[X] → K[X] := fun h => g*h+a
  have hi : Function.Injective t :=
    fun _ _ he => mul_left_cancel₀ hg.ne_zero (add_right_cancel he)
  have hs : (mon d).image t = progression (m+d) g a := by
    apply Finset.eq_of_subset_of_card_le
    · intro f hf
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨hh, hd⟩ := mem_mon_iff.mp hh
      have hd' : (g*h).natDegree = m+d := by
        rw [natDegree_mul hg.ne_zero hh.ne_zero, heg, hd]
      rw [mem_progression]
      exact ⟨⟨(hg.mul hh).add_of_left (degree_lt_degree (by omega)),
        (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans hd'⟩,
        h, add_sub_cancel_right _ _⟩
    · rw [progression_card hg (by omega), heg, Nat.add_sub_cancel_left,
        Finset.card_image_of_injective _ hi, card_mon]
  rw [← hs, Finset.sum_image hi.injOn]

theorem quadratic_affine {m d : ℕ} {g a : K[X]} (hg : g.Monic) (he : g.natDegree = m)
    (ha : a.natDegree < m) (k : ℕ) :
    quadraticCount (m+d) k g a =
      ∑ h ∈ mon d, ∑ u ∈ mon k, (bezoutFiber (m+d) k (g*h+a) u).card :=
  sum_translate (fun f => ∑ u ∈ mon k, (bezoutFiber (m+d) k f u).card) hg he ha

theorem ap_quadratic {n : ℕ} (hn : 1 ≤ n) (g a : K[X]) :
    ap n g a = ∑ k ∈ range n, unitWeight (Fintype.card K) (n-k) * quadraticCount n k g a := by
  rw [ap_unitPair]
  simp only [pair_quadratic hn]

end

section

def expansion (T : ℕ → ℝ) (M : ℝ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (α c : ι → ℂ), (∑ i ∈ s, ‖c i‖) ≤ M ∧
    ∀ r : ℕ, 1 ≤ r → (T r : ℂ) = ∑ i ∈ s, c i * α i ^ r

namespace expansion

variable {U V : ℕ → ℝ} {A B : ℝ}

theorem mono (h : expansion U A) (hab : A ≤ B) : expansion U B := by
  obtain ⟨I,s,α,c,hh,he⟩ := h
  exact ⟨I,s,α,c,hh.trans hab,he⟩

theorem congr (h : expansion U A) (hUV : ∀ r, 1 ≤ r → V r = U r) : expansion V A := by
  obtain ⟨I,s,α,c,hh,he⟩ := h
  exact ⟨I,s,α,c,hh,fun r hr => by rw [hUV r hr, he r hr]⟩

end expansion

theorem expansion.apply_poles {U : ℕ → ℝ} {B C R : ℝ} (h : expansion U B)
    (hC : 0 ≤ C) (hR : 0 < R) (hb : ∀ s : ℕ, 1 ≤ s → |U s| ≤ C * R^s) :
    |U 1| ≤ B * R := by
  obtain ⟨I,s,α,c,hm,he⟩ := h
  simpa using from_traces hC hR hb s α c hm he 1 le_rfl

end

section

variable {K : Type} [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]

def liftedCount (n : ℕ) (g a : K[X]) (k s : ℕ) : ℝ :=
  if hs : 1 ≤ s then
    let _ : NeZero s := ⟨by omega⟩
    let _ := Fintype.ofFinite (FiniteField.Extension K p s)
    let i := algebraMap K (FiniteField.Extension K p s)
    (quadraticCount n k (g.map i) (a.map i) : ℝ)
  else 0

theorem liftedCount_eq (n : ℕ) (g a : K[X]) (k : ℕ) {s : ℕ} [NeZero s] :
    liftedCount p n g a k s =
      let _ := Fintype.ofFinite (FiniteField.Extension K p s)
      let i := algebraMap K (FiniteField.Extension K p s)
      (quadraticCount n k (g.map i) (a.map i) : ℝ) := by
  rw [liftedCount, dite_eq_left (show 1 ≤ s from NeZero.pos s)]

variable {p}

def weakInput (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) (g a b : K[X]) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 1 ≤ r →
    |liftedAP p n g a r - liftedAP p n g b r| ≤
      C * radius (Fintype.card K) (n-g.natDegree) ^ r

end

/- Express power sums as logarithmic derivatives. -/

section

abbrev PS (R : Type) [CommRing R] := PowerSeries R

section General

variable {R S : Type} [CommRing R] [CommRing S]

def logs (T : ℕ → R) : PS R := PowerSeries.mk (fun k => if k = 0 then 0 else T k)

def IsZeta (T : ℕ → R) (F : PS R) : Prop :=
  PowerSeries.constantCoeff F = 1 ∧ PowerSeries.X * PowerSeries.derivative F = logs T * F

theorem euler_derivative (F : PS R) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative F) =
      (k:R) * PowerSeries.coeff k F := by
  cases k
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_succ, mul_comm]

theorem logs_coeff (T : ℕ → R) (k : ℕ) :
    PowerSeries.coeff k (logs T) = if k = 0 then 0 else T k :=
  PowerSeries.coeff_mk _ _

theorem logs_mul_coeff (T : ℕ → R) (F : PS R) (k : ℕ) :
    PowerSeries.coeff k (logs T * F) =
      ∑ j ∈ Finset.Icc 1 k, T j * PowerSeries.coeff (k-j) F := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (logs T) * PowerSeries.coeff j F)]
  simp only [logs_coeff, ite_mul, zero_mul]
  have he : ((range k.succ).filter fun j => j ≠ 0) = Icc 1 k := by
    ext j
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [← he, Finset.sum_filter]
  simp

theorem IsZeta.of_coeff {T : ℕ → R} {F : PS R} (h0 : PowerSeries.coeff 0 F = 1)
    (h : ∀ k : ℕ, (k:R) * PowerSeries.coeff k F =
      ∑ j ∈ Icc 1 k, T j * PowerSeries.coeff (k-j) F) : IsZeta T F := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff] at h0
  refine ⟨h0, ?_⟩
  ext n
  rw [euler_derivative, logs_mul_coeff, h]

theorem IsZeta.map {T : ℕ → R} {F : PS R} (h : IsZeta T F) (f : R →+* S) :
    IsZeta (fun n => f (T n)) (PowerSeries.map f F) := by
  apply IsZeta.of_coeff
  · rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, h.1, map_one]
  intro k
  have he := congrArg (PowerSeries.coeff k) h.2
  rw [euler_derivative, logs_mul_coeff] at he
  simp only [PowerSeries.coeff_map]
  simpa only [map_sum, map_mul, map_natCast] using congrArg f he

end General

theorem logs_add {R : Type} [CommRing R] (T V : ℕ → R) :
    logs (fun k => T k + V k) = logs T + logs V := by
  ext n
  rw [map_add, logs_coeff, logs_coeff, logs_coeff]
  split <;> simp

theorem IsZeta.mul {R : Type} [CommRing R] {T V : ℕ → R} {F G : PS R}
    (h : IsZeta T F) (h' : IsZeta V G) :
    IsZeta (fun k => T k + V k) (F*G) := by
  refine ⟨by rw [map_mul, h.1, h'.1, one_mul],?_⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, logs_add]
  linear_combination G * h.2 + F * h'.2

theorem IsZeta.same {R : Type} [CommRing R] [IsDomain R]
    {T V : ℕ → R} {F : PS R} (h : IsZeta T F) (h' : IsZeta V F) {k : ℕ} (hk : 1 ≤ k) :
    T k = V k := by
  have hF : F ≠ 0 := by
    intro he
    have h0 := h.1
    rw [he, map_zero] at h0
    exact zero_ne_one h0
  have he := mul_right_cancel₀ hF (h.2.symm.trans h'.2)
  have hh := congrArg (PowerSeries.coeff k) he
  simpa only [logs_coeff, ite_eq_right (show ¬ k = 0 by omega)] using hh

theorem polynomial_zeta {P : ℂ[X]} (hP : P.coeff 0 = 1) :
    ∃ (r : ℕ) (α : Fin r → ℂ), r = P.natDegree ∧ IsZeta (powers α) (P : PS ℂ) := by
  obtain ⟨r, hr, α, he⟩ := factor_polynomial hP
  refine ⟨r, α, hr, IsZeta.of_coeff ?_ ?_⟩
  · rwa [Polynomial.coeff_coe]
  rintro (_|k)
  · simp
  simp only [Polynomial.coeff_coe]
  exact (newton_identity he k).symm

theorem expansion_of_rational {T : ℕ → ℝ} {F : PS ℂ} (h : IsZeta (fun k => (T k : ℂ)) F)
    {P Q : ℂ[X]} (hQ : Q.coeff 0 = 1) (hF : (Q : PS ℂ) * F = (P : PS ℂ)) :
    expansion T ((P.natDegree:ℝ) + Q.natDegree) := by
  have hP : P.coeff 0 = 1 := by
    have he := congrArg PowerSeries.constantCoeff hF
    rw [map_mul,h.1,mul_one, ← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
      Polynomial.coeff_coe,hQ] at he
    exact he.symm
  obtain ⟨r,α,hr,ha⟩ := polynomial_zeta hP
  obtain ⟨s,β,hs,hb⟩ := polynomial_zeta hQ
  have hx := hb.mul h
  rw [hF] at hx
  rw [← hr, ← hs]
  let z := Sum.elim α β
  let c : Fin r ⊕ Fin s → ℂ := Sum.elim (fun _ => -1) (fun _ => 1)
  refine ⟨Fin r ⊕ Fin s, univ,z,c,?_,?_⟩
  · simp [Fintype.sum_sum_type,c]
  intro n hn
  have he := hx.same ha hn
  simp only [Fintype.sum_sum_type,z,c,Sum.elim_inl,Sum.elim_inr, neg_mul, one_mul]
  simp only [powers] at he
  rw [Finset.sum_neg_distrib] at he
  rw [Finset.sum_neg_distrib] at he
  rw [Finset.sum_neg_distrib]
  linear_combination he

theorem expansion_of_integer_zeta {M : ℕ → ℤ} {F : PS ℚ}
    (h : IsZeta (fun n => (M n : ℚ)) F) {P Q : ℚ[X]} (hQ : Q.coeff 0 = 1)
    (hF : (Q : PS ℚ)*F = (P : PS ℚ)) :
    expansion (fun n => (M n : ℝ)) ((P.natDegree:ℝ) + Q.natDegree) := by
  let i := algebraMap ℚ ℂ
  have hh := h.map i
  have ht : (fun n => i (M n : ℚ)) = (fun n => ((M n : ℝ) : ℂ)) := by
    ext n
    simp [i]
  rw [ht] at hh
  have he (R : ℚ[X]) : PowerSeries.map i (R : PS ℚ) = (R.map i : PS ℂ) := by
    ext n
    rw [PowerSeries.coeff_map,Polynomial.coeff_coe,Polynomial.coeff_coe,Polynomial.coeff_map]
  have hr := congrArg (PowerSeries.map i) hF
  rw [map_mul,he,he] at hr
  have hl : (Q.map i).coeff 0 = 1 := by rw [Polynomial.coeff_map,hQ,map_one]
  simpa only [natDegree_map] using expansion_of_rational hh hl hr

end

section
open Function

def integerOrbits (M : ℕ → ℤ) : Prop :=
  ∃ b : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n →
    M n = ∑ k ∈ Icc 1 n, if k ∣ n then (k:ℤ) * b k else 0

section

variable {X : Type} (F : X → X) (V : ℕ → Finset X)
    (h : ∀ n, 1 ≤ n → ∀ x, x ∈ V n ↔ IsPeriodicPt F n x)

def primitiveSet (n : ℕ) : Finset X := (V n).filter fun x => minimalPeriod F x = n

include h

theorem primitive_iff {n : ℕ} (hn : 1 ≤ n) (x : X) :
    x ∈ primitiveSet F V n ↔ minimalPeriod F x = n := by
  rw [primitiveSet, Finset.mem_filter, h n hn, isPeriodicPt_iff_minimalPeriod_dvd]
  exact ⟨And.right, fun he => ⟨dvd_of_eq he,he⟩⟩

theorem orbit_card {n : ℕ} (hn : 1 ≤ n) (c : Cycle X)
    (hc : c ∈ (primitiveSet F V n).image (periodicOrbit F)) :
    ((primitiveSet F V n).filter fun x => periodicOrbit F x = c).card = n := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
  have hm := (primitive_iff F V h hn x).mp hx
  have hp := minimalPeriod_pos_iff_mem_periodicPts.mp (show 0 < minimalPeriod F x by omega)
  have he : ((primitiveSet F V n).filter fun y => periodicOrbit F y = periodicOrbit F x) =
      (range (minimalPeriod F x)).image (fun j => F^[j] x) := by
    ext y
    rw [Finset.mem_filter, primitive_iff F V h hn, Finset.mem_image]
    constructor
    · rintro ⟨hy,he⟩
      have hy' := minimalPeriod_pos_iff_mem_periodicPts.mp (show 0 < minimalPeriod F y by omega)
      have ht := self_mem_periodicOrbit hy'
      rw [he, mem_periodicOrbit_iff hp] at ht
      obtain ⟨j,hj⟩ := ht
      exact ⟨j % minimalPeriod F x,Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
        iterate_mod_minimalPeriod_eq.trans hj⟩
    · rintro ⟨j,_,rfl⟩
      have hq := periodicOrbit_apply_iterate_eq hp j
      refine ⟨?_,hq⟩
      have hh := congrArg Cycle.length hq
      rwa [periodicOrbit_length, periodicOrbit_length, hm] at hh
  rw [he, Finset.card_image_of_injOn, Finset.card_range, hm]
  exact iterate_injOn_Iio_minimalPeriod.mono (fun i hi => Finset.mem_range.mp hi)

end

theorem orbits_of_fixed {X : Type} (F : X → X) (V : ℕ → Finset X)
    (h : ∀ n, 1 ≤ n → ∀ x, x ∈ V n ↔ IsPeriodicPt F n x)
    {M : ℕ → ℤ} (hM : ∀ n, 1 ≤ n → M n = (V n).card) : integerOrbits M := by
  refine ⟨fun n => ((primitiveSet F V n).image (periodicOrbit F)).card,?_⟩
  intro n hn
  have ht (x : X) (hx : x ∈ V n) : minimalPeriod F x ∈ Icc 1 n := by
    have hp := (h n hn x).mp hx
    exact Finset.mem_Icc.mpr ⟨hp.minimalPeriod_pos hn, hp.minimalPeriod_le hn⟩
  rw [hM n hn, Finset.card_eq_sum_card_fiberwise (show Set.MapsTo (minimalPeriod F) (↑(V n))
    (↑(Icc 1 n)) from ht), Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hp := (Finset.mem_Icc.mp hk).1
  split
  · rename_i hkn
    have hs : ((V n).filter fun x => minimalPeriod F x = k) = primitiveSet F V k := by
      ext x
      rw [Finset.mem_filter, primitive_iff F V h hp, h n hn, isPeriodicPt_iff_minimalPeriod_dvd]
      exact ⟨And.right,fun he => ⟨he.symm ▸ hkn,he⟩⟩
    rw [hs]
    have hc := Finset.card_eq_sum_card_fiberwise (f:=periodicOrbit F)
      (s:=primitiveSet F V k) (t:=(primitiveSet F V k).image (periodicOrbit F))
      (fun x hx => Finset.mem_image_of_mem _ hx)
    rw [Finset.sum_congr rfl (orbit_card F V h hp), Finset.sum_const, smul_eq_mul, Nat.mul_comm] at hc
    exact_mod_cast hc
  · rename_i hkn
    have hs : ((V n).filter fun x => minimalPeriod F x = k) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
      exact hkn (he ▸ ((h n hn _).mp hx).minimalPeriod_dvd)
    simp [hs]

end

section

theorem arch_zeta {M : ℕ → ℤ} {F : PS ℚ} (h : IsZeta (fun n => (M n : ℚ)) F)
    {B : ℝ} (hb : ∀ n, 1 ≤ n → |(M n : ℝ)| ≤ B^n) (k : ℕ) :
    |((PowerSeries.coeff k F : ℚ) : ℝ)| ≤ B^k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k = 0
    · simp [hk,PowerSeries.coeff_zero_eq_constantCoeff,h.1]
    have h1 : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have he := congrArg (PowerSeries.coeff k) h.2
    rw [euler_derivative, logs_mul_coeff] at he
    have he' := congrArg (fun r : ℚ => (r:ℝ)) he
    push_cast at he'
    apply le_of_mul_le_mul_left _ h1
    rw [← abs_of_pos h1, ← abs_mul]
    change (k:ℝ) * (↑(PowerSeries.coeff k F) : ℝ) = _ at he'
    rw [he', abs_of_pos h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Icc 1 k, B^k := by
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hj
        rw [abs_mul]
        have h3 := ih (k-j) (by omega)
        exact (mul_le_mul (hb j hl) h3 (abs_nonneg _) ((abs_nonneg _).trans (hb _ hl))).trans_eq
          (by rw [← pow_add,Nat.add_sub_of_le hr])
      _ = _ := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

theorem coefficient_finite {R : Type} [CommRing R] {F G H : PS R} {k : ℕ}
    (h : ∀ i ≤ k, PowerSeries.coeff i F = PowerSeries.coeff i G) :
    PowerSeries.coeff k (F*H) = PowerSeries.coeff k (G*H) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i.1 (le_trans (Nat.le_add_right i.1 i.2) (HasAntidiagonal.mem_antidiagonal.mp hi).le)]

end

section
open Dwork

theorem zeta_expSeries (M : ℕ → ℤ) :
    IsZeta (fun k => (M k : ℚ)) (PowerSeries.mk (expSeriesCoeff M)) := by
  refine IsZeta.of_coeff (by rw [PowerSeries.coeff_mk, expSeriesCoeff_zero]) ?_
  rintro (_|k)
  · simp
  simp only [PowerSeries.coeff_mk]
  rw [expSeriesCoeff_succ, mul_inv_cancel_left₀ (by positivity)]
  rw [Fin.sum_univ_eq_sum_range (fun i => (M (i + 1) : ℚ) * expSeriesCoeff M (k - i))]
  refine Finset.sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc]
    have := Finset.mem_range.mp hi
    omega
  · intro i _ j _ he
    omega
  · intro j hj
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hj
    exact ⟨j-1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    simp

theorem integral_zeta {M : ℕ → ℤ} (hM : integerOrbits M) :
    ∃ a : ℕ → ℤ, IsZeta (fun k => (M k : ℚ)) (PowerSeries.mk (fun n => (a n : ℚ))) := by
  obtain ⟨b,hb⟩ := hM
  have h := zeta_expSeries M
  suffices hall : ∀ k, ∃ z : ℤ, PowerSeries.coeff k (PowerSeries.mk (expSeriesCoeff M)) = (z:ℚ) by
    choose a ha using hall
    have he : PowerSeries.mk (expSeriesCoeff M) = PowerSeries.mk (fun n => (a n : ℚ)) := by
      ext k
      rw [ha k, PowerSeries.coeff_mk]
    exact ⟨a,he ▸ h⟩
  apply coeff_exp_int_of_euler_factors M _ h.1 h.2
  intro N
  let G (d : ℕ) := (invOneSubXPow d) ^ (b d)
  let L (d : ℕ) := PowerSeries.C (b d : ℤ) *
    PowerSeries.mk (fun j => if j ≠ 0 ∧ d ∣ j then (d : ℤ) else 0)
  refine ⟨∏ d ∈ Icc 1 N, G d,?_,?_⟩
  · simp [G,constantCoeff_invOneSubXPow]
  intro k hk
  have hG : ∀ d ∈ Icc 1 N, PowerSeries.X * PowerSeries.derivative (G d) = L d * G d :=
    fun d hd => X_mul_derivative_pow_eq (X_mul_derivative_invOneSubXPow (Finset.mem_Icc.mp hd).1) _
  rw [X_mul_derivative_prod_eq _ G L hG]
  apply coefficient_finite
  intro j hj
  rw [map_sum,PowerSeries.coeff_mk]
  simp only [L,PowerSeries.coeff_C_mul,PowerSeries.coeff_mk]
  by_cases hz : j = 0
  · simp [hz]
  rw [ite_eq_right hz, hb j (by omega)]
  simp only [hz,ne_eq,not_false_eq_true, true_and, mul_ite,mul_zero]
  rw [← Finset.sum_subset (show Icc 1 j ⊆ Icc 1 N from
    Finset.Icc_subset_Icc_right (hj.trans (Finset.mem_Icc.mp hk).2))
    (f:=fun d => if d ∣ j then (b d : ℤ)*d else 0) ?_]
  · simp only [mul_comm]
  intro d hd hno
  exact ite_eq_right fun hdj => hno (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1,
    Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hdj⟩)

end

end

section
open Filter Dwork
open scoped Classical Topology
section

variable {p : ℕ} [Fact p.Prime] {J : Type}

open Finset

abbrev Lattice (J : Type) := J → ℕ

def height [Fintype J] (v : Lattice J) : ℕ := ∑ j, v j

theorem height_zero [Fintype J] : height (0 : Lattice J) = 0 := by simp [height]

theorem height_add [Fintype J] (v w : Lattice J) :
    height (v+w) = height v + height w := by simp [height,Finset.sum_add_distrib]

theorem height_smul [Fintype J] (v : Lattice J) (n : ℕ) :
    height (n • v) = n * height v := by simp [height,Finset.mul_sum]

def monValue [Fintype J] (v : Lattice J) (z : J → ℂ_[p]) : ℂ_[p] := ∏ j, z j ^ v j

theorem monValue_smul [Fintype J] (v : Lattice J) (z : J → ℂ_[p]) (n : ℕ) :
    monValue (n • v) z = (monValue v z)^n := by
  simp only [monValue,Pi.smul_apply,smul_eq_mul, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => by rw [Nat.mul_comm,pow_mul]

theorem monValue_add [Fintype J] (v w : Lattice J) (z : J → ℂ_[p]) :
    monValue (v+w) z = monValue v z * monValue w z := by
  simp [monValue,pow_add,Finset.prod_mul_distrib]

theorem monValue_pow [Fintype J] (v : Lattice J) (z : J → ℂ_[p]) (n : ℕ) :
    monValue v (fun j => z j ^ n) = monValue (n • v) z := by
  simp [monValue,pow_mul]

end

section
open Finset
section

variable {p : ℕ} [Fact p.Prime] {J : Type}

theorem balance_lattice {r q : ℕ} (hr : 0 < r) (i j a b k : Lattice J) :
    q • i = k + a ∧ r • k = j + b ↔
      q • i - a = k ∧ (r*q) • i = j + (r • a + b) := by
  rw [mul_smul]
  constructor
  · rintro ⟨h,h'⟩
    rw [h,add_tsub_cancel_right,smul_add,h']
    exact ⟨rfl,by ac_rfl⟩
  · rintro ⟨rfl,h⟩
    have hle : a ≤ q • i := by
      intro u
      have he := congrFun h u
      simp only [Pi.smul_apply, smul_eq_mul,Pi.add_apply] at he
      exact le_of_mul_le_mul_left (by omega : r * a u ≤ r * (q * i u)) hr
    have he := tsub_add_cancel_of_le hle
    refine ⟨he.symm,?_⟩
    apply add_right_cancel (b:=r • a)
    rw [← smul_add,he,h]
    ac_rfl

end

section

variable {p : ℕ} [Fact p.Prime] {J : Type}

theorem diagonal_condition {Q : ℕ} (hQ : 2 ≤ Q) (i v : Lattice J) :
    Q • i = i + v ↔ (fun j => v j / (Q-1)) = i ∧ ∀ j, Q-1 ∣ v j := by
  have hr : 0 < Q-1 := by omega
  have he : Q • i = i + (Q-1) • i := by
    simpa only [one_smul, Nat.add_sub_of_le (show 1 ≤ Q by omega)] using add_smul 1 (Q-1) i
  rw [he,add_right_inj]
  constructor
  · rintro rfl
    constructor
    · ext j
      simp [Nat.mul_div_cancel_left _ hr]
    intro j
    simp
  · rintro ⟨rfl,h⟩
    ext j
    simpa only [Pi.smul_apply,smul_eq_mul] using Nat.mul_div_cancel' (h j)

end

section

variable {p : ℕ} [Fact p.Prime] {J : Type}

variable {d s : ℕ}

abbrev FExt (p d s : ℕ) [Fact p.Prime] := ↥(FqSubfield p d s)

def unitLift (x : (FExt p d s)ˣ) : ℂ_[p] := teichLift p (x : FExt p d s).1

theorem sum_power_primitive {N : ℕ} {ζ : ℂ_[p]} (h : IsPrimitiveRoot ζ N) (k : ℕ) :
    (∑ i : Fin N, (ζ^i.val)^k) = if N ∣ k then (N:ℂ_[p]) else 0 := by
  have he (i : ℕ) : (ζ^i)^k = (ζ^k)^i := by rw [← pow_mul,Nat.mul_comm,pow_mul]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => (ζ^k)^i)]
  split
  · rename_i hk
    simp [(h.pow_eq_one_iff_dvd k).mpr hk]
  · rename_i hk
    have hx : ζ^k-1 ≠ 0 := sub_ne_zero.mpr (mt (h.pow_eq_one_iff_dvd k).mp hk)
    apply mul_right_cancel₀ hx
    rw [geom_sum_mul,zero_mul,← he,h.pow_eq_one,one_pow,sub_self]

theorem field_ge (hd : 1 ≤ d) (hs : 1 ≤ s) : 2 ≤ p^(d*s) := by
  have hp := Fact.out (p:=p.Prime)
  exact hp.two_le.trans (le_self_pow₀ hp.one_le (Nat.mul_ne_zero (by omega) (by omega)))

theorem sum_unitLift (hd : 1 ≤ d) (hs : 1 ≤ s) (k : ℕ) :
    (∑ x : (FExt p d s)ˣ, unitLift x ^ k) =
      if p^(d*s)-1 ∣ k then ((p^(d*s)-1 : ℕ) : ℂ_[p]) else 0 := by
  let N := p^(d*s)-1
  have hN : 1 ≤ N := by have := field_ge (p:=p) hd hs; unfold N; omega
  obtain ⟨ζ,hζ⟩ := exists_isPrimitiveRoot_padicComplex (p:=p) hN
  obtain ⟨e,he⟩ := exists_teichLift_units_equiv hd hs hζ
  exact (Fintype.sum_equiv e _ (fun i => (ζ^i.val)^k) fun x =>
    congrArg (fun a => a^k) (he x)).trans (sum_power_primitive hζ k)

end

section

variable {p : ℕ} [Fact p.Prime] {J : Type}
variable {d s : ℕ}

abbrev psiField (p d s : ℕ) [Fact p.Prime] : AddChar (FExt p d s) ℂ_[p] :=
  canonicalAddChar p d s (dworkTheta p 1) dworkTheta_one_pow_p

theorem sum_to_prod {R T : Type} [AddCommMonoid R] (χ : AddChar R ℂ_[p]) (a : T → R)
    (v : Finset T) : χ (∑ i ∈ v, a i) = ∏ i ∈ v, χ (a i) := by
  induction v using Finset.induction_on with
  | empty => simp
  | @insert i v hi ih => rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

theorem teich_base_frob (c : FExt p d 1) (hd : 1 ≤ d) (r : ℕ) :
    (teichLift p c.1)^((p^d)^r) = teichLift p c.1 := by
  have hc := (mem_fqSubfield_of_pos hd (le_refl 1)).mp c.2
  rw [mul_one] at hc
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ,pow_mul,ih,teichLift_pow_eq_self hd hc]

end

section

variable {p : ℕ} [Fact p.Prime] {J : Type}
variable {d s : ℕ}
variable {I : Type}

theorem char_ortho (z : FExt p d s) :
    (∑ y, psiField p d s (y*z)) = if z = 0 then (Fintype.card (FExt p d s):ℂ_[p]) else 0 := by
  split
  · rename_i h
    simp [h]
  · rename_i hz
    have hn : psiField p d s ≠ 1 :=
      canonicalAddChar_ne_one p d s dworkTheta_one_pow_p dworkTheta_one_ne_one
    exact (Fintype.sum_equiv (Equiv.mulRight₀ z hz) _ (psiField p d s)
      (fun y => rfl)).trans (AddChar.sum_eq_zero_of_ne_one hn)

abbrev solutionSet {K L : Type} [Field K] [Field L] (f : K →+* L) (P : I → MvPolynomial J K) :=
  {x : J → L // ∀ i, MvPolynomial.eval₂Hom f x (P i) = 0}

def geoCount (P : I → MvPolynomial J (FExt p d 1)) (s : ℕ) : ℤ :=
  Nat.card (solutionSet (fqSubfieldIncl p d s) P)

end

/- Count fixed points of Frobenius on polynomial systems. -/

section

variable {p : ℕ} [Fact p.Prime] {J : Type}
variable {d s : ℕ}
variable {I : Type}

section Transport

variable {K L L' : Type} [Field K] [Field L] [Field L'] {f : K →+* L} {g : K →+* L'}
    {P : I → MvPolynomial J K}

theorem transported (e : L →+* L') (he : e.comp f = g) (x : J → L) :
    (∀ i, MvPolynomial.eval₂Hom f x (P i) = 0) ↔
      ∀ i, MvPolynomial.eval₂Hom g (fun j => e (x j)) (P i) = 0 := by
  refine forall_congr' fun i => ?_
  rw [← he,← MvPolynomial.map_eval₂Hom]
  exact (map_eq_zero_iff e e.injective).symm

def pushPoint (e : L →+* L') (he : e.comp f = g) (x : solutionSet f P) : solutionSet g P :=
  ⟨fun j => e (x.1 j),(transported e he _).mp x.2⟩

theorem pushPoint_injective (e : L →+* L') (he : e.comp f = g) :
    Function.Injective (pushPoint (P:=P) e he) := by
  intro x y h
  exact Subtype.ext (funext fun j => e.injective (congrArg (fun z => z.1 j) h))

end Transport

open Function

abbrev geometricPoints (P : I → MvPolynomial J (FExt p d 1)) :=
  solutionSet (FqSubfield p d 1).subtype P

variable (P : I → MvPolynomial J (FExt p d 1))

def toGeometric (s : ℕ) : solutionSet (fqSubfieldIncl p d s) P → geometricPoints P :=
  pushPoint (FqSubfield p d s).subtype rfl

def geoFrob (hd : 1 ≤ d) : geometricPoints P → geometricPoints P :=
  pushPoint (iterateFrobenius (AlgebraicClosure (ZMod p)) p d) (by
    ext x
    change (iterateFrobenius _ p d) x.val = x.val
    rw [iterateFrobenius_def]
    simpa using (mem_fqSubfield_of_pos hd (le_refl 1)).mp x.2)

theorem geoFrob_iter (hd : 1 ≤ d) (s : ℕ) (x : geometricPoints P) (j : J) :
    ((geoFrob P hd)^[s] x).1 j = (x.1 j) ^ (p^(d*s)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [iterate_succ_apply']
    change (iterateFrobenius _ p d) (((geoFrob P hd)^[s] x).1 j) = _
    rw [iterateFrobenius_def,ih,Nat.mul_succ,pow_add,← pow_mul]

theorem periodic_iff (hd : 1 ≤ d) (hs : 1 ≤ s) (x : geometricPoints P) :
    x ∈ Set.range (toGeometric P s) ↔ IsPeriodicPt (geoFrob P hd) s x := by
  change _ ↔ (geoFrob P hd)^[s] x = x
  constructor
  · rintro ⟨y,rfl⟩
    apply Subtype.ext
    funext j
    rw [geoFrob_iter]
    exact (mem_fqSubfield_of_pos hd hs).mp (y.1 j).2
  · intro h
    have hc (j : J) : x.1 j ∈ FqSubfield p d s :=
      (mem_fqSubfield_of_pos hd hs).mpr ((geoFrob_iter P hd s x j).symm.trans
        (congrArg (fun z => z.1 j) h))
    let y : J → FExt p d s := fun j => ⟨x.1 j,hc j⟩
    refine ⟨⟨y,?_⟩,rfl⟩
    exact (transported (P:=P) (FqSubfield p d s).subtype rfl y).mpr x.2

theorem geo_orbits [Fintype J] (hd : 1 ≤ d) : integerOrbits (geoCount P) := by
  let V (s : ℕ) := univ.image (toGeometric P s)
  apply orbits_of_fixed (geoFrob P hd) V
  · intro s hs x
    rw [← periodic_iff P hd hs]
    simp [V, Set.mem_range]
  intro s _
  have h : Injective (toGeometric P s) :=
    pushPoint_injective (f:=fqSubfieldIncl p d s) (P:=P) (FqSubfield p d s).subtype rfl
  dsimp only [V,geoCount]
  rw [Finset.card_image_of_injective _ h,card_univ,Nat.card_eq_fintype_card]

end

section

variable {p : ℕ} [Fact p.Prime] {J : Type}
variable {d s : ℕ}
variable {I : Type}

variable {K : Type} [Field K]

theorem geoCount_congr {L : Type} [Field L] (P : I → MvPolynomial J K)
    (b : K →+* FExt p d 1) (f : K →+* L) (e : L ≃+* FExt p d s)
    (he : e.toRingHom.comp f = (fqSubfieldIncl p d s).comp b) :
    geoCount (fun i => (P i).map b) s = (Nat.card (solutionSet f P) : ℤ) := by
  let R : (J → L) ≃ (J → FExt p d s) := Equiv.piCongrRight (fun _ => e.toEquiv)
  unfold geoCount
  symm
  apply congrArg Nat.cast
  apply Nat.card_congr
  refine Equiv.subtypeEquiv R (fun x => ?_)
  simp only [MvPolynomial.eval₂Hom_map_hom]
  exact transported (P:=P) e.toRingHom he x

variable [Fintype K] [CharP K p]

theorem geoCount_extension [NeZero s] (hd : 1 ≤ d)
    (e : K ≃+* FExt p d 1) (P : I → MvPolynomial J K) :
    geoCount (fun i => (P i).map e.toRingHom) s =
      (Nat.card (solutionSet (algebraMap K (FiniteField.Extension K p s)) P) : ℤ) := by
  let a := (fqSubfieldIncl p d s).comp e.toRingHom
  let _ : Algebra K (FExt p d s) := a.toAlgebra
  have hk : Fintype.card K = p^d := by
    simpa only [mul_one] using (Fintype.card_congr e.toEquiv).trans
      (card_fqSubfield p d 1 hd le_rfl)
  have hr : Module.finrank K (FExt p d s) = s := by
    apply Nat.pow_right_injective (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
    dsimp only
    rw [← Module.card_eq_pow_finrank,card_fqSubfield p d s hd (NeZero.pos s),pow_mul,hk]
  let f := (FiniteField.algEquivExtension K p s (FExt p d s) hr).symm
  exact geoCount_congr P _ _ f.toRingEquiv (RingHom.ext fun x => f.commutes x)

end

end

end

section
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical ComplexConjugate
section

variable {K L : Type} [Field K] [Field L] {m n k D : ℕ}

section
variable {R S : Type} [CommRing R] [CommRing S]

def stdLow (v : Fin n → R) : R[X] := ∑ i : Fin n, C (v i) * X^i.val

def stdMon (v : Fin n → R) : R[X] := X^n + stdLow v

theorem map_stdLow (f : R →+* S) (v : Fin n → R) :
    (stdLow v).map f = stdLow (fun i => f (v i)) := by
  simp [stdLow,Polynomial.map_sum]

theorem map_stdMon (f : R →+* S) (v : Fin n → R) :
    (stdMon v).map f = stdMon (fun i => f (v i)) := by
  rw [stdMon,stdMon,Polynomial.map_add,map_stdLow,Polynomial.map_pow,Polynomial.map_X]

end

theorem stdLow_inj : Function.Injective (stdLow (R:=K) (n:=n)) := by
  intro x y h
  funext i
  have hc := congrArg (fun P : K[X] => P.coeff i.val) h
  simpa only [stdLow,polyOfVec_coeff,dite_eq_left i.isLt] using hc

theorem deg_stdLow (v : Fin n → K) : (stdLow v).degree < (n : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro i hi
  rw [stdLow,polyOfVec_coeff,dite_eq_right (not_lt.mpr hi)]

theorem mon_stdMon (v : Fin n → K) : (stdMon v).Monic ∧ (stdMon v).natDegree = n := by
  have hd : (stdLow v).degree < (X^n : K[X]).degree := by simpa using deg_stdLow v
  exact ⟨(monic_X_pow n).add_of_left hd, (natDegree_add_eq_left_of_degree_lt hd).trans
    (natDegree_X_pow _)⟩

section

variable [Fintype K] [DecidableEq K] {A : Type} [AddCommMonoid A]

theorem sum_low_vec (n : ℕ) (F : K[X] → A) :
    (∑ u ∈ low n, F u) = ∑ v : Fin n → K, F (stdLow v) :=
  Finset.sum_image stdLow_inj.injOn

theorem sum_mon_vec (n : ℕ) (F : K[X] → A) :
    (∑ u ∈ mon n, F u) = ∑ v : Fin n → K, F (stdMon v) := by
  rw [mon,Finset.sum_image (fun _ _ _ _ he => add_left_cancel he),sum_low_vec]
  rfl

theorem sum_bezout_vec (n k : ℕ) (f u : K[X]) :
    (bezoutFiber n k f u).card = ∑ v : Fin n → K, ∑ w : Fin k → K,
      if u * stdLow v - f * stdLow w = 1 then 1 else 0 := by
  rw [bezoutFiber,Finset.card_filter,Finset.sum_product,sum_low_vec]
  exact Finset.sum_congr rfl (fun _ _ => sum_low_vec _ _)

theorem quad_vec {g a : K[X]} (hg : g.Monic) (he : g.natDegree = m)
    (ha : a.natDegree < m) (D k : ℕ) :
    quadraticCount (m+D) k g a = ∑ h : Fin D → K, ∑ u : Fin k → K,
      ∑ v : Fin (m+D) → K, ∑ w : Fin k → K,
        if stdMon u * stdLow v - (g*stdMon h+a) * stdLow w = 1 then 1 else 0 := by
  rw [quadratic_affine hg he ha,sum_mon_vec]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [sum_mon_vec]
  exact Finset.sum_congr rfl (fun _ _ => sum_bezout_vec _ _ _ _)

end

end

section

variable {K : Type} [Field K] {f u : K[X]}

theorem mul_degree_lt {v : K[X]} {n : ℕ} (hu : u.Monic)
    (hv : v.degree < (n : WithBot ℕ)) :
    (u*v).degree < ((u.natDegree+n:ℕ) : WithBot ℕ) := by
  rw [degree_mul, degree_eq_natDegree hu.ne_zero, Nat.cast_add]
  exact WithBot.add_lt_add_left (by simp) hv

end

section

variable {K L : Type} [Field K] [Field L] {m n k D : ℕ}

abbrev QuadJ (D n k : ℕ) := Fin D ⊕ Fin k ⊕ Fin n ⊕ Fin k

def quadResidual {R : Type} [CommRing R] (g a : R[X]) (z : QuadJ D n k → R) : R[X] :=
  let h := stdMon (n:=D) (fun j => z (.inl j))
  let u := stdMon (n:=k) (fun j => z (.inr (.inl j)))
  let v := stdLow (n:=n) (fun j => z (.inr (.inr (.inl j))))
  let w := stdLow (n:=k) (fun j => z (.inr (.inr (.inr j))))
  u * v - (g*h+a) * w - 1

def quadPoly (D n k : ℕ) (g a : K[X]) (i : Fin (n+k)) : MvPolynomial (QuadJ D n k) K :=
  (quadResidual (g.map MvPolynomial.C) (a.map MvPolynomial.C)
    (fun j : QuadJ D n k => MvPolynomial.X j)).coeff i.val

theorem eval_quadPoly (f : K →+* L) (g a : K[X]) (z : QuadJ D n k → L) (i : Fin (n+k)) :
    MvPolynomial.eval₂Hom f z (quadPoly D n k g a i) =
      (quadResidual (g.map f) (a.map f) z).coeff i.val := by
  have hf : (MvPolynomial.eval₂Hom f z).comp MvPolynomial.C = f :=
    RingHom.ext fun x => MvPolynomial.eval₂Hom_C f z x
  unfold quadPoly
  rw [← Polynomial.coeff_map]
  simp only [quadResidual,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_add,
    Polynomial.map_one,Polynomial.map_map,hf,map_stdMon,map_stdLow,MvPolynomial.eval₂Hom_X']

theorem deg_quadResidual {g a : K[X]} (hg : g.Monic) (he : g.natDegree = m)
    (ha : a.natDegree < m) (hn : 1 ≤ m+D) (z : QuadJ D (m+D) k → K) :
    (quadResidual g a z).degree < ((m+D+k:ℕ) : WithBot ℕ) := by
  let h := stdMon (n:=D) (fun j => z (.inl j))
  let u := stdMon (n:=k) (fun j => z (.inr (.inl j)))
  let v := stdLow (n:=m+D) (fun j => z (.inr (.inr (.inl j))))
  let w := stdLow (n:=k) (fun j => z (.inr (.inr (.inr j))))
  have hu : u.Monic ∧ u.natDegree = k := mon_stdMon _
  have hh : h.Monic ∧ h.natDegree = D := mon_stdMon _
  have hp : (g*h).natDegree = m+D := by rw [natDegree_mul hg.ne_zero hh.1.ne_zero,he,hh.2]
  have hf : (g*h+a).Monic := (hg.mul hh.1).add_of_left (degree_lt_degree (by omega))
  have hd : (g*h+a).natDegree = m+D :=
    (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans hp
  have hv : v.degree < ((m+D:ℕ) : WithBot ℕ) := deg_stdLow _
  have hw : w.degree < (k : WithBot ℕ) := deg_stdLow _
  change (u*v - (g*h+a)*w - 1).degree < _
  apply (degree_sub_le _ _).trans_lt
  refine max_lt ((degree_sub_le _ _).trans_lt (max_lt ?_ ?_)) ?_
  · simpa only [hu.2,Nat.add_comm k (m+D)] using mul_degree_lt hu.1 hv
  · simpa only [hd] using mul_degree_lt hf hw
  · rw [degree_one]
    exact WithBot.coe_lt_coe.mpr (show 0 < m+D+k by omega)

theorem quadPoly_iff {g a : K[X]} (hg : g.Monic) (he : g.natDegree = m)
    (ha : a.natDegree < m) (hn : 1 ≤ m+D) (f : K →+* L) (z : QuadJ D (m+D) k → L) :
    (∀ i, MvPolynomial.eval₂Hom f z (quadPoly D (m+D) k g a i) = 0) ↔
        quadResidual (g.map f) (a.map f) z = 0 := by
  simp_rw [eval_quadPoly]
  constructor
  · intro h
    have hl := deg_quadResidual (a:=a.map f) (hg.map f) (by rwa [natDegree_map]) (by rwa [natDegree_map]) hn z
    ext j
    rw [Polynomial.coeff_zero]
    by_cases hj : j < m+D+k
    · exact h ⟨j,hj⟩
    exact coeff_eq_zero_of_degree_lt
      (hl.trans_le (WithBot.coe_le_coe.mpr (not_lt.mp hj)))
  · intro h i
    rw [h, Polynomial.coeff_zero]

theorem sum_coproduct {U V R A : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Fintype R] [AddCommMonoid A]
    (F : (U ⊕ V → R) → A) :
    (∑ z, F z) = ∑ x : U → R, ∑ y : V → R, F (Sum.elim x y) := by
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow U V R).symm F,Fintype.sum_prod_type]
  rfl

theorem quad_solution_card [Fintype L] [DecidableEq L] {g a : K[X]} (hg : g.Monic)
    (he : g.natDegree = m) (ha : a.natDegree < m) (hn : 1 ≤ m+D) (f : K →+* L) (k : ℕ) :
    Nat.card (solutionSet f (quadPoly D (m+D) k g a)) =
      quadraticCount (m+D) k (g.map f) (a.map f) := by
  rw [quad_vec (hg.map f) (by rwa [natDegree_map]) (by rwa [natDegree_map]) D k]
  simp only [solutionSet,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,
    quadPoly_iff hg he ha hn]
  unfold QuadJ
  rw [sum_coproduct]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [sum_coproduct]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sum_coproduct]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  exact if_congr sub_eq_zero rfl rfl

end

section

variable {K L : Type} [Field K] [Field L] {m n k D : ℕ}

theorem quadratic_mod [Fintype K] [DecidableEq K] (n k : ℕ) (g a : K[X]) :
    quadraticCount n k g (a % g) = quadraticCount n k g a := by
  have he : progression n g (a % g) = progression n g a := by
    ext f
    rw [mem_progression,mem_progression,congr_mod]
  rw [quadraticCount,quadraticCount,he]

variable [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem liftedAP_quadratic {n : ℕ} (hn : 1 ≤ n) (g a : K[X]) (s : ℕ) (hs : 1 ≤ s) :
    liftedAP p n g a s = ∑ k ∈ range n, unitWeight ((Fintype.card K : ℝ)^s) (n-k) *
      liftedCount p n g a k s := by
  let _ : NeZero s := ⟨by omega⟩
  let E := FiniteField.Extension K p s
  let _ := Fintype.ofFinite E
  let i := algebraMap K E
  have he : (Fintype.card E : ℝ) = (Fintype.card K : ℝ)^s := by
    rw [Module.card_eq_pow_finrank (K:=K), FiniteField.finrank_extension K p s, Nat.cast_pow]
  have hx := ap_quadratic hn (g.map i) (a.map i)
  rw [he] at hx
  simp only [liftedAP_pos,liftedCount_eq]
  exact hx

end

end

section
open Dwork Finset Filter
open scoped Classical Topology BigOperators

/- Triangular changes of basis preserve the Hankel determinant. -/

section

variable {p : ℕ} [Fact p.Prime]

section Algebra

variable {A : Type} [CommRing A]

def toeplitz (h : ℕ → A) (m : ℕ) : Matrix (Fin (m+1)) (Fin (m+1)) A :=
  Matrix.of fun i j => if j.val ≤ i.val then h (i.val-j.val) else 0

theorem toeplitz_det {h : ℕ → A} (hh : h 0 = 1) (m : ℕ) : (toeplitz h m).det = 1 := by
  have hl : (toeplitz h m).IsLowerTriangular := by
    intro i j hij
    exact ite_eq_right (not_le.mpr hij)
  refine (Matrix.det_of_isLowerTriangular _ hl).trans ?_
  exact Finset.prod_eq_one fun i _ => by simp [toeplitz, hh]

def colConv (h a : ℕ → A) (i j : ℕ) : A :=
  ∑ u ∈ range (i+1), h (i-u) * a (u+j)

def rowCol (h a : ℕ → A) (i j : ℕ) : A :=
  ∑ v ∈ range (j+1), colConv h a i v * h (j-v)

theorem left_conv (h a : ℕ → A) (m : ℕ) (i j : Fin (m+1)) :
    (toeplitz h m * hankelMatrix a m) i j = colConv h a i.val j.val := by
  simp only [Matrix.mul_apply,toeplitz,Matrix.of_apply,hankelMatrix_apply,ite_mul,zero_mul]
  rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ i.val then h (i.val-k) * a (k+j.val) else 0)]
  rw [← Finset.sum_subset (Finset.range_mono (show i.val+1 ≤ m+1 by omega)) (by
    intro k _ hk
    exact ite_eq_right (fun he => hk (mem_range.mpr (by omega))))]
  exact Finset.sum_congr rfl fun k hk => ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hk))

theorem both_conv (h a : ℕ → A) (m : ℕ) (i j : Fin (m+1)) :
    (toeplitz h m * hankelMatrix a m * (toeplitz h m).transpose) i j =
      rowCol h a i.val j.val := by
  rw [Matrix.mul_apply]
  simp only [left_conv]
  simp only [Matrix.transpose_apply,toeplitz,Matrix.of_apply,mul_ite,mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    if k ≤ j.val then colConv h a i.val k * h (j.val-k) else 0)]
  rw [← Finset.sum_subset (Finset.range_mono (show j.val+1 ≤ m+1 by omega)) (by
    intro k _ hk
    exact ite_eq_right (fun he => hk (mem_range.mpr (by omega))))]
  exact Finset.sum_congr rfl fun k hk => ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hk))

theorem colConv_succ (h a : ℕ → A) (i j : ℕ) :
    colConv h a (i+1) j = h (i+1) * a j + colConv h a i (j+1) := by
  rw [colConv,Finset.sum_range_succ',colConv,add_comm]
  simp [Nat.add_comm,Nat.add_left_comm]

theorem rowCol_succ (h a : ℕ → A) (i j : ℕ) :
    rowCol h a (i+1) j = rowCol h a i (j+1) + h (i+1) * colConv h a j 0 -
      colConv h a i 0 * h (j+1) := by
  rw [rowCol,rowCol,Finset.sum_range_succ' (fun v => colConv h a i v * h (j+1-v))]
  simp only [colConv_succ,Nat.sub_zero,Nat.add_sub_add_right,add_mul,Finset.sum_add_distrib]
  have he : (∑ v ∈ range (j+1), h (i+1) * a v * h (j-v)) = h (i+1) * colConv h a j 0 := by
    rw [colConv,Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by simp only [Nat.add_zero]; ac_rfl
  rw [he]
  ring

end Algebra

end

section

variable {p : ℕ} [Fact p.Prime]

variable {h a : ℕ → ℂ_[p]} {R B : ℝ}

def coeffCap (h : ℕ → ℂ_[p]) (R B : ℝ) : Prop :=
  ∀ i : ℕ, ‖h i‖ * R^i ≤ B

theorem mul_cap {b x : ℂ_[p]} {i j : ℕ} (hR : 0 ≤ R)
    (hb : ‖b‖ * R^i ≤ B) (hx : ‖x‖ * R^j ≤ B) :
    ‖b * x‖ * R^(i+j) ≤ B^2 := by
  have hB := (by positivity : 0 ≤ ‖b‖ * R^i).trans hb
  rw [norm_mul, pow_add, mul_mul_mul_comm, sq]
  exact mul_le_mul hb hx (by positivity) hB

theorem plus_cap {b x : ℂ_[p]} {r : ℝ} (hr : 0 ≤ r)
    (hb : ‖b‖ * r ≤ B) (hx : ‖x‖ * r ≤ B) :
    ‖b + x‖ * r ≤ B := by
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max b x) hr).trans ?_
  rw [max_mul_of_nonneg _ _ hr]
  exact max_le hb hx

theorem both_conv_cap (hR : 0 ≤ R) (h0 : h 0 = 1)
    (hh : coeffCap h R B) (hg : ∀ i, ‖colConv h a i 0‖ * R^i ≤ B)
    (i j : ℕ) : ‖rowCol h a i j‖ * R^(i+j) ≤ B^2 := by
  induction i generalizing j with
  | zero =>
    have he : rowCol h a 0 j = colConv h a j 0 := by
      simp only [rowCol,colConv,Nat.add_zero,Finset.sum_range_one,Nat.sub_zero,
        Nat.zero_add,h0,one_mul]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    have hB : 1 ≤ B := by simpa [h0] using hh 0
    rw [he,zero_add]
    exact (hg _).trans (le_self_pow₀ hB (by decide))
  | succ i ih =>
    rw [rowCol_succ, sub_eq_add_neg]
    apply plus_cap (by positivity)
    · apply plus_cap (by positivity)
      · simpa only [Nat.succ_add, Nat.add_succ] using ih (j+1)
      exact mul_cap hR (hh _) (hg _)
    · rw [norm_neg,Nat.succ_add,← Nat.add_succ]
      exact mul_cap hR (hg _) (hh _)

theorem perm_add_total (m : ℕ) (σ : Equiv.Perm (Fin (m+1))) :
    (∑ i, ((σ i).val + i.val)) = m * (m+1) := by
  rw [Finset.sum_add_distrib,Equiv.sum_comp σ (fun i => i.val), ← mul_two]
  rw [Fin.sum_univ_eq_sum_range (fun i => i),Finset.sum_range_id_mul_two,Nat.add_sub_cancel,Nat.mul_comm]

theorem norm_sign_cast {K : Type} [NormedField K] (z : ℤˣ) : ‖((z:ℤ):K)‖ = 1 := by
  rcases Int.units_eq_one_or z with rfl | rfl <;> simp

theorem double_det_bound (hR : 0 < R) (h0 : h 0 = 1)
    (hh : coeffCap h R B) (hg : ∀ i, ‖colConv h a i 0‖ * R^i ≤ B)
    (m : ℕ) : ‖(hankelMatrix a m).det‖ * R^(m*(m+1)) ≤ (B^2)^(m+1) := by
  let M := toeplitz h m * hankelMatrix a m * (toeplitz h m).transpose
  have hc : M.det = (hankelMatrix a m).det := by
    simp only [M,Matrix.det_mul,Matrix.det_transpose,toeplitz_det h0,one_mul,mul_one]
  rw [← hc,Matrix.det_apply']
  apply norm_sum_mul_le (by positivity) (by positivity)
  intro σ _
  rw [norm_mul,norm_sign_cast,one_mul,norm_prod,← perm_add_total m σ,← Finset.prod_pow_eq_pow_sum]
  rw [← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ _i : Fin (m+1), B^2 := by
      apply Finset.prod_le_prod₀ (by intros; positivity)
      intro i _
      rw [show M (σ i) i = _ from both_conv h a m (σ i) i]
      exact both_conv_cap hR.le h0 hh hg _ _
    _ = _ := by simp

end

section

variable {p : ℕ} [Fact p.Prime]

theorem cast_hankel {R : Type} [CommRing R] (a : ℕ → ℤ) (m : ℕ) :
    (hankelMatrix (fun i => (a i : R)) m).det = ((hankelMatrix a m).det : R) := by
  exact ((Int.castRingHom R).map_det (hankelMatrix a m)).symm

theorem arch_hankel {a : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, |(a i : ℝ)| ≤ C^i) (m : ℕ) :
    |((hankelMatrix a m).det : ℝ)| ≤ (((m:ℝ)+1)*C^m)^(m+1) := by
  rw [← cast_hankel,← Real.norm_eq_abs,Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin (m+1)), C^(m*(m+1)) := by
      refine Finset.sum_le_sum (fun σ _ => ?_)
      rw [norm_mul,norm_sign_cast,one_mul,norm_prod,← perm_add_total m σ,
        ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ha _
    _ = (Nat.factorial (m+1) : ℝ) * C^(m*(m+1)) := by
      rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_pow,← pow_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow (m+1)) (by positivity)

/- The valuation argument follows BorelDwork from the public Goldbach library,
   adapted from Google DeepMind formal-papers under Apache-2.0. -/
theorem int_cp_norm (z : ℤ) : ‖(z : ℂ_[p])‖ = ‖(z : ℚ_[p])‖ := by
  rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p]) z]
  exact PadicComplex.norm_extends' p _

theorem product_lower {z : ℤ} (hz : z ≠ 0) : 1 ≤ |(z:ℝ)| * ‖(z:ℂ_[p])‖ := by
  have hp := (Fact.out (p:=p.Prime)).pos
  have hd : p^padicValInt p z ∣ z.natAbs := by
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr (padicValInt_dvd (p:=p) z)
  have hl : (p:ℝ)^padicValInt p z ≤ |(z:ℝ)| := by
    have h' : ((p^padicValInt p z : ℕ) : ℤ) ≤ |z| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hd
    exact_mod_cast h'
  rw [int_cp_norm,Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hz),
    Padic.valuation_intCast,zpow_neg,zpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    one_mul]
  exact hl

theorem hankel_zero {a : ℕ → ℤ} {C R B : ℝ} {m : ℕ}
    (hC : 0 ≤ C) (ha : ∀ i, |(a i : ℝ)| ≤ C^i) (hR : 0 < R)
    (hsmall : ((m:ℝ)+1)*C^m * B^2 < R^m)
    (h : ‖(hankelMatrix (fun n => (a n : ℂ_[p])) m).det‖ * R^(m*(m+1)) ≤ (B^2)^(m+1)) :
    (hankelMatrix (fun n => (a n : ℚ)) m).det = 0 := by
  rw [cast_hankel]
  rw [cast_hankel] at h
  suffices hz : (hankelMatrix a m).det = 0 by simp [hz]
  by_contra hz
  have h1 := product_lower (p:=p) hz
  have h2 := mul_le_mul (arch_hankel hC ha m) h (by positivity) (by positivity)
  rw [← mul_assoc,← mul_pow] at h2
  have h3 := (le_mul_of_one_le_left (by positivity) h1).trans h2
  rw [pow_mul] at h3
  exact (not_lt.mpr h3) (pow_lt_pow_left₀ hsmall (by positivity) (by omega))

end

/- Bound both degrees after cancellation. -/

section

variable {p : ℕ} [Fact p.Prime]
open Polynomial

theorem ps_ne_zero {H : ℚ[X]} (h : H ≠ 0) : (H : PS ℚ) ≠ 0 := by
  intro he
  exact h (Polynomial.coe_injective ℚ (he.trans Polynomial.coe_zero.symm))

theorem rat_reduce {F : PS ℚ} {P Q : ℚ[X]} (hQ : Q.coeff 0 = 1)
    (hF : (Q : PS ℚ)*F = P) :
    ∃ U V : ℚ[X], IsCoprime U V ∧ V.coeff 0 ≠ 0 ∧ (V : PS ℚ)*F = U := by
  obtain ⟨U,hU⟩ := EuclideanDomain.gcd_dvd_left P Q
  obtain ⟨V,hV⟩ := EuclideanDomain.gcd_dvd_right P Q
  let g := EuclideanDomain.gcd P Q
  have h0 : g.coeff 0 * V.coeff 0 = 1 := by
    rw [hV] at hQ
    change (g * V).coeff 0 = 1 at hQ
    rw [← Polynomial.coeff_coe,Polynomial.coe_mul,PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul,← PowerSeries.coeff_zero_eq_constantCoeff,
      Polynomial.coeff_coe,Polynomial.coeff_coe] at hQ
    exact hQ
  have h1 := left_ne_zero_of_mul_eq_one h0
  have hg : g ≠ 0 := fun he => h1 (by rw [he,Polynomial.coeff_zero])
  refine ⟨U,V,?_,right_ne_zero_of_mul_eq_one h0,?_⟩
  · let A := EuclideanDomain.gcdA P Q
    let B := EuclideanDomain.gcdB P Q
    have h : g = P*A+Q*B := EuclideanDomain.gcd_eq_gcd_ab _ _
    refine ⟨A,B,mul_left_cancel₀ hg ?_⟩
    change P = g*U at hU
    change Q = g*V at hV
    linear_combination -h - A*hU - B*hV
  · apply mul_left_cancel₀ (ps_ne_zero hg)
    rw [← mul_assoc,← Polynomial.coe_mul,← Polynomial.coe_mul,← hU,← hV,hF]

theorem rational_normalize {F : PS ℚ} {U V : ℚ[X]} (hV : V.coeff 0 ≠ 0)
    (hF : (V : PS ℚ)*F = U) :
    ∃ P Q : ℚ[X], P.natDegree ≤ U.natDegree ∧ Q.natDegree ≤ V.natDegree ∧
      Q.coeff 0 = 1 ∧ (Q : PS ℚ)*F = P := by
  let c := (V.coeff 0)⁻¹
  refine ⟨C c*U,C c*V,natDegree_C_mul_le _ _,natDegree_C_mul_le _ _,?_,?_⟩
  · rw [coeff_C_mul,inv_mul_cancel₀ hV]
  · rw [Polynomial.coe_mul,Polynomial.coe_mul,mul_assoc,hF]

end

section

variable {p : ℕ} [Fact p.Prime]
open Polynomial

variable {m : ℕ}

def flipCol (v : Fin (m+1) → ℚ) : ℚ[X] :=
  PowerSeries.trunc (m+1) (PowerSeries.mk (fun j => if h : j < m+1 then v ⟨m-j,by omega⟩ else 0))

theorem flipCol_le (v : Fin (m+1) → ℚ) : (flipCol v).natDegree ≤ m :=
  Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt _ _)

theorem flipCol_val (v : Fin (m+1) → ℚ) (i : ℕ) (hi : i ≤ m) :
    (flipCol v).coeff (m-i) = v ⟨i,by omega⟩ := by
  simp only [flipCol, PowerSeries.coeff_trunc,PowerSeries.coeff_mk,
    ite_eq_left (show m-i < m+1 by omega),dite_eq_left (show m-i < m+1 by omega)]
  congr 1
  exact Fin.ext (Nat.sub_sub_self hi)

theorem flipCol_ne {v : Fin (m+1) → ℚ} (hv : v ≠ 0) : flipCol v ≠ 0 := by
  intro he
  apply hv
  funext i
  have h := flipCol_val v i.val (by omega)
  rw [he,Polynomial.coeff_zero] at h
  exact h.symm

theorem flipCol_mul (v : Fin (m+1) → ℚ) (a : ℕ → ℚ) (j : ℕ) :
    PowerSeries.coeff (m+j) ((flipCol v : PS ℚ) * PowerSeries.mk a) =
      ∑ i : Fin (m+1), v i * a (i.val+j) := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k =>
    PowerSeries.coeff i (flipCol v : PS ℚ) * PowerSeries.coeff k (PowerSeries.mk a))]
  simp only [PowerSeries.coeff_mk, Polynomial.coeff_coe]
  rw [← Finset.sum_subset (Finset.range_mono (show m+1 ≤ m+j+1 by omega)) (by
    intro k _ hk
    have hlt : (flipCol v).natDegree < k := (flipCol_le v).trans_lt (by
      rw [Finset.mem_range] at hk; omega)
    rw [coeff_eq_zero_of_natDegree_lt hlt,zero_mul])]
  rw [← Finset.sum_range_reflect, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_sub_cancel, flipCol_val _ _ (by omega),show m+j-(m-i.val)=i.val+j by omega]

theorem hankel_short {a : ℕ → ℚ} (h : (hankelMatrix a m).det = 0) :
    ∃ R S : ℚ[X], R ≠ 0 ∧ R.natDegree ≤ m ∧ S.degree < (m:WithBot ℕ) ∧
      ∀ k ≤ 2*m, PowerSeries.coeff k ((R : PS ℚ) * PowerSeries.mk a) =
        PowerSeries.coeff k (S : PS ℚ) := by
  obtain ⟨v,hv,hk⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  let F := (flipCol v : PS ℚ) * PowerSeries.mk a
  refine ⟨flipCol v, PowerSeries.trunc m F,flipCol_ne hv,flipCol_le _,
    PowerSeries.degree_trunc_lt _ _,?_⟩
  intro k hk'
  rw [Polynomial.coeff_coe,PowerSeries.coeff_trunc]
  split
  · rfl
  rename_i hle
  let j : Fin (m+1) := ⟨k-m,by omega⟩
  rw [show k = m+j.val from (by dsimp only [j]; omega),flipCol_mul]
  simpa only [Matrix.vecMul,dotProduct,hankelMatrix_apply,Pi.zero_apply] using congrFun hk j

end

section

variable {p : ℕ} [Fact p.Prime]
open Polynomial

theorem hankel_nonsingular {a : ℕ → ℚ} {U V : ℚ[X]} (huv : IsCoprime U V)
    (hV : V.coeff 0 ≠ 0) (hF : (V : PS ℚ) * PowerSeries.mk a = U)
    (hU : U ≠ 0) {m : ℕ} (hm : m = max U.natDegree (V.natDegree-1)) :
    (hankelMatrix a m).det ≠ 0 := by
  intro he
  obtain ⟨R,S,hR,hRdeg,hSdeg,h⟩ := hankel_short he
  have hv : V ≠ 0 := fun hc => hV (by rw [hc,Polynomial.coeff_zero])
  have hr : (R*U).natDegree ≤ 2*m := (natDegree_mul_le).trans (by omega)
  have hs : (S*V).degree ≤ ((2*m:ℕ):WithBot ℕ) := by
    by_cases hz : S = 0
    · simp [hz]
    have hs' := natDegree_lt_iff_degree_lt hz |>.mpr hSdeg
    rw [degree_eq_natDegree (mul_ne_zero hz hv)]
    have hc : (S*V).natDegree ≤ 2*m := natDegree_mul_le.trans (by omega)
    exact WithBot.coe_le_coe.mpr hc
  have heq : R*U = S*V := by
    ext k
    by_cases hk : k ≤ 2*m
    · have hh := coefficient_finite (H:=(V:PS ℚ)) (k:=k) fun i hi => h i (hi.trans hk)
      rw [mul_assoc,mul_comm (PowerSeries.mk a),hF,← Polynomial.coe_mul,← Polynomial.coe_mul,
        Polynomial.coeff_coe, Polynomial.coeff_coe] at hh
      exact hh
    rw [coeff_eq_zero_of_natDegree_lt (hr.trans_lt (not_le.mp hk)),
      coeff_eq_zero_of_degree_lt (hs.trans_lt (WithBot.coe_lt_coe.mpr (not_le.mp hk)))]
  have hn : S ≠ 0 := fun hz => mul_ne_zero hR hU (heq.trans (by rw [hz,zero_mul]))
  have h1 : U ∣ S := huv.dvd_of_dvd_mul_right (by rw [← heq]; exact dvd_mul_left _ _)
  have h2 : V ∣ R := huv.symm.dvd_of_dvd_mul_right (by rw [heq]; exact dvd_mul_left _ _)
  have h₁ := natDegree_le_of_dvd h1 hn
  have h₂ := natDegree_le_of_dvd h2 hR
  have h₃ := (natDegree_lt_iff_degree_lt hn).mpr hSdeg
  omega

theorem rational_degree {a : ℕ → ℚ} (h0 : a 0 = 1)
    {M : ℕ} (hd : ∀ m ≥ M, (hankelMatrix a m).det = 0) :
    ∃ P Q : ℚ[X], Q.coeff 0 = 1 ∧ P.natDegree < M ∧ Q.natDegree ≤ M ∧
      (Q : PS ℚ)*PowerSeries.mk a = P := by
  obtain ⟨P,Q,hQ,h⟩ := exists_rat_poly_of_hankel_det_eq_zero a ⟨M,hd⟩
  obtain ⟨U,V,huv,hV,hF⟩ := rat_reduce hQ h
  have hU : U ≠ 0 := by
    intro hz
    apply hV
    have he := congrArg PowerSeries.constantCoeff hF
    rw [hz,Polynomial.coe_zero,map_zero,map_mul,← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_mk,h0,mul_one,Polynomial.coeff_coe] at he
    exact he
  have hl : max U.natDegree (V.natDegree-1) < M :=
    lt_of_not_ge fun hh => hankel_nonsingular huv hV hF hU rfl (hd _ hh)
  obtain ⟨A,B,hA,hB,h1,h2⟩ := rational_normalize hV hF
  exact ⟨A,B,h1,by omega,by omega,h2⟩

end

section

variable {p : ℕ} [Fact p.Prime]

theorem IsZeta.reverse {R : Type} [CommRing R] {F : PS R} {T : ℕ → R}
    (h : IsZeta T F) : ∃ G : PS R, IsZeta (fun i => -T i) G ∧ F*G = 1 := by
  have hu : IsUnit F := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [h.1]; exact isUnit_one)
  obtain ⟨G,hG⟩ := hu.exists_right_inv
  refine ⟨G,⟨?_,?_⟩,hG⟩
  · simpa only [map_mul,h.1,one_mul,map_one] using congrArg PowerSeries.constantCoeff hG
  have hn : logs (fun i => -T i) = -logs T := by
    ext i
    rw [map_neg,logs_coeff,logs_coeff]
    split <;> simp
  have he := congrArg PowerSeries.derivative hG
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_one_eq_zero] at he
  apply hu.mul_right_cancel
  rw [hn]
  linear_combination PowerSeries.X * he - G * h.2

theorem IsZeta.diff {R : Type} [CommRing R] {F G : PS R} {T U : ℕ → R}
    (h : IsZeta T F) (h' : IsZeta U G) :
    ∃ W : PS R, IsZeta (fun i => T i - U i) W ∧ W * G = F := by
  obtain ⟨V,hV,hg⟩ := h'.reverse
  refine ⟨F*V,?_,?_⟩
  · simpa only [sub_eq_add_neg] using h.mul hV
  · rw [mul_assoc,mul_comm V,hg,mul_one]

theorem IsZeta.recursion {R : Type} [Field R] [CharZero R] {F : PS R} {T : ℕ → R}
    (h : IsZeta T F) {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff k F =
      (k : R)⁻¹ * ∑ j ∈ Icc 1 k, T j * PowerSeries.coeff (k-j) F := by
  have he := congrArg (PowerSeries.coeff k) h.2
  rw [euler_derivative,logs_mul_coeff] at he
  rw [← he,inv_mul_cancel_left₀ (by exact_mod_cast (by omega : k ≠ 0))]

theorem zeta_limit {U : ℕ → ℕ → ℂ_[p]} {T : ℕ → ℂ_[p]}
    {Z : ℕ → PS ℂ_[p]} {F : PS ℂ_[p]}
    (hZ : ∀ N, IsZeta (U N) (Z N)) (hF : IsZeta T F)
    (h : ∀ i, 1 ≤ i → Tendsto (fun N => U N i) atTop (𝓝 (T i))) (k : ℕ) :
    Tendsto (fun N => PowerSeries.coeff k (Z N)) atTop (𝓝 (PowerSeries.coeff k F)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : 1 ≤ k
    · simp only [hF.recursion hk, fun N => (hZ N).recursion hk]
      refine Tendsto.const_mul _ (tendsto_finsetSum _ fun i hi => ?_)
      have h1 := (mem_Icc.mp hi).1
      exact (h i h1).mul (ih (k-i) (by omega))
    · have : k = 0 := by omega
      simp only [this,PowerSeries.coeff_zero_eq_constantCoeff,hF.1, fun N => (hZ N).1]
      exact tendsto_const_nhds

theorem hankel_limit {Z : ℕ → ℕ → ℂ_[p]} {F : ℕ → ℂ_[p]}
    (h : ∀ k, Tendsto (fun N => Z N k) atTop (𝓝 (F k))) (m : ℕ) :
    Tendsto (fun N => (hankelMatrix (Z N) m).det) atTop (𝓝 (hankelMatrix F m).det) := by
  simp only [Matrix.det_apply',hankelMatrix_apply]
  exact tendsto_finsetSum _ fun _ _ => Tendsto.const_mul _ (tendsto_finsetProd _ fun _ _ => h _)

end

section

variable {p : ℕ} [Fact p.Prime]

variable {R B C : ℝ}

def capSeries (G : PS ℂ_[p]) (R B : ℝ) : Prop :=
  coeffCap (fun i => PowerSeries.coeff i G) R B

theorem capSeries.mul (hR : 0 < R) {F G : PS ℂ_[p]} (hf : capSeries F R B)
    (hg : capSeries G R C) : capSeries (F*G) R (B*C) := by
  intro i
  have hb : 0 ≤ B := (by positivity : 0 ≤ ‖PowerSeries.coeff 0 F‖ * R^0).trans (hf 0)
  have hc : 0 ≤ C := (by positivity : 0 ≤ ‖PowerSeries.coeff 0 G‖ * R^0).trans (hg 0)
  dsimp only
  rw [PowerSeries.coeff_mul]
  refine norm_sum_mul_le (by positivity) (by positivity) (fun j hj => ?_)
  rw [norm_mul,← HasAntidiagonal.mem_antidiagonal.mp hj,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hf _) (hg _) (by positivity) hb

def capped (T : ℕ → ℂ_[p]) (R B : ℝ) : Prop :=
  ∃ (U V : ℕ → ℕ → ℂ_[p]),
    (∀ i, 1 ≤ i → Tendsto (fun N => U N i - V N i) atTop (𝓝 (T i))) ∧
    ∀ N, ∃ G H : PS ℂ_[p], IsZeta (U N) G ∧ IsZeta (V N) H ∧
      capSeries G R B ∧ capSeries H R B

namespace capped

variable {T S : ℕ → ℂ_[p]}

theorem neg (h : capped T R B) : capped (fun i => -T i) R B := by
  obtain ⟨U,V,h,e⟩ := h
  refine ⟨V,U,fun i hi => ?_,fun N => ?_⟩
  · simpa only [neg_sub] using (h i hi).neg
  obtain ⟨G,H,hG,hH,hg,hh⟩ := e N
  exact ⟨H,G,hH,hG,hh,hg⟩

theorem add (hR : 0 < R) (h : capped T R B) (h' : capped S R C) :
    capped (fun i => T i + S i) R (B*C) := by
  obtain ⟨U,V,h,e⟩ := h
  obtain ⟨U',V',h',e'⟩ := h'
  refine ⟨fun N i => U N i + U' N i,fun N i => V N i + V' N i,fun i hi => ?_,fun N => ?_⟩
  · simpa only [sub_add_sub_comm] using (h i hi).add (h' i hi)
  obtain ⟨G,H,hG,hH,hg,hh⟩ := e N
  obtain ⟨G',H',hG',hH',hg',hh'⟩ := e' N
  exact ⟨_,_,hG.mul hG',hH.mul hH',hg.mul hR hg',hh.mul hR hh'⟩

theorem hankel (h : capped T R B) (hR : 0 < R)
    {F : PS ℂ_[p]} (hF : IsZeta T F) (m : ℕ) :
    ‖(hankelMatrix (fun k => PowerSeries.coeff k F) m).det‖ * R^(m*(m+1)) ≤ (B^2)^(m+1) := by
  obtain ⟨U,V,h,e⟩ := h
  choose G H hG hH hg hh using e
  choose Z hZ he using (fun N => (hG N).diff (hH N))
  have hlim := hankel_limit (Z:=fun N k => PowerSeries.coeff k (Z N))
    (F:=fun k => PowerSeries.coeff k F) (zeta_limit hZ hF h) m
  refine le_of_tendsto (hlim.norm.mul_const _) (Eventually.of_forall fun N => ?_)
  have h0 := (hH N).1
  rw [← PowerSeries.coeff_zero_eq_constantCoeff] at h0
  apply double_det_bound hR h0 (hh N)
  intro i
  have hc : colConv (fun k => PowerSeries.coeff k (H N))
      (fun k => PowerSeries.coeff k (Z N)) i 0 = PowerSeries.coeff i (G N) := by
    rw [← he N,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => PowerSeries.coeff j (Z N) * PowerSeries.coeff k (H N)),colConv]
    exact Finset.sum_congr rfl (fun _ _ => by rw [Nat.add_zero,mul_comm])
  rw [hc]
  exact hg N i

end capped

end

/- Keep track of integrality under sums, differences and twists. -/

section

variable {p : ℕ} [Fact p.Prime]

def IntegralTrace (T : ℕ → ℤ) : Prop :=
  ∃ a : ℕ → ℤ, IsZeta (fun k => (T k : ℚ)) (PowerSeries.mk (fun k => (a k : ℚ)))

namespace IntegralTrace

variable {T U : ℕ → ℤ}

theorem zero : IntegralTrace (fun _ => 0) := by
  refine ⟨fun i => if i = 0 then 1 else 0,IsZeta.of_coeff ?_ ?_⟩
  · simp
  intro k
  by_cases hk : k = 0 <;> simp [hk]

theorem congr (ht : IntegralTrace T) (he : ∀ n, 1 ≤ n → U n = T n) : IntegralTrace U := by
  obtain ⟨a,ha⟩ := ht
  have hh : logs (fun k => (U k : ℚ)) = logs (fun k => (T k : ℚ)) := by
    ext k
    rw [logs_coeff,logs_coeff]
    split
    · rfl
    rw [he k (by omega)]
  exact ⟨a,ha.1,hh.symm ▸ ha.2⟩

theorem intSeries_of {F : PS ℤ}
    (h : IsZeta (fun k => (T k:ℚ)) (PowerSeries.map (Int.castRingHom ℚ) F)) : IntegralTrace T := by
  refine ⟨fun k => PowerSeries.coeff k F,?_⟩
  have he : PowerSeries.map (Int.castRingHom ℚ) F =
      PowerSeries.mk (fun k => ((PowerSeries.coeff k F : ℤ) : ℚ)) := by
    ext n
    rw [PowerSeries.coeff_mk,PowerSeries.coeff_map]
    rfl
  exact he ▸ h

theorem intSeries (h : IntegralTrace T) :
    ∃ F : PS ℤ, IsZeta (fun k => (T k:ℚ)) (PowerSeries.map (Int.castRingHom ℚ) F) := by
  obtain ⟨a,ha⟩ := h
  have he : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk a) =
      PowerSeries.mk (fun n => (a n:ℚ)) := by
    ext n
    rw [PowerSeries.coeff_mk,PowerSeries.coeff_map,PowerSeries.coeff_mk]
    rfl
  exact ⟨_,he.symm ▸ ha⟩

theorem add (ht : IntegralTrace T) (hu : IntegralTrace U) :
    IntegralTrace (fun k => T k + U k) := by
  obtain ⟨F,hF⟩ := ht.intSeries
  obtain ⟨G,hG⟩ := hu.intSeries
  apply intSeries_of (F:=F*G)
  simp only [map_mul,Int.cast_add]
  exact hF.mul hG

theorem neg (ht : IntegralTrace T) : IntegralTrace (fun k => -T k) := by
  obtain ⟨F,hF⟩ := ht.intSeries
  have hf : IsZeta T F := by
    apply IsZeta.of_coeff
    · have hc := hF.1
      rw [← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map] at hc
      exact_mod_cast (show ((PowerSeries.coeff 0 F:ℤ):ℚ) = 1 from hc)
    intro k
    have he := congrArg (PowerSeries.coeff k) hF.2
    rw [euler_derivative,logs_mul_coeff] at he
    simp only [PowerSeries.coeff_map,Int.coe_castRingHom] at he
    exact_mod_cast he
  obtain ⟨G,hG,_⟩ := hf.reverse
  exact intSeries_of (by simpa using hG.map (Int.castRingHom ℚ))

theorem sub (ht : IntegralTrace T) (hu : IntegralTrace U) :
    IntegralTrace (fun k => T k - U k) := by
  simpa only [sub_eq_add_neg] using ht.add hu.neg

theorem multiple (ht : IntegralTrace T) (b : ℕ) :
    IntegralTrace (fun k => (b:ℤ) * T k) := by
  induction b with
  | zero => simpa using zero
  | succ b ih => simpa only [Nat.cast_succ,add_mul,one_mul] using ih.add ht

theorem twist (ht : IntegralTrace T) (q : ℤ) :
    IntegralTrace (fun k => q^k * T k) := by
  obtain ⟨a,h⟩ := ht
  refine ⟨fun n => q^n * a n,IsZeta.of_coeff ?_ ?_⟩
  · have he := h.1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_mk] at he
    simp only [PowerSeries.coeff_mk,pow_zero,one_mul,he]
  intro k
  have he := congrArg (PowerSeries.coeff k) h.2
  rw [euler_derivative,logs_mul_coeff] at he
  simp only [PowerSeries.coeff_mk] at he
  simp only [PowerSeries.coeff_mk,Int.cast_mul,Int.cast_pow]
  rw [mul_left_comm,he,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hl := (mem_Icc.mp hj).2
  have hx : (q:ℚ)^k = (q:ℚ)^j * q^(k-j) := by rw [← pow_add,Nat.add_sub_of_le hl]
  rw [hx]
  ring

theorem sum {I : Type} (s : Finset I) (T : I → ℕ → ℤ) (h : ∀ i ∈ s, IntegralTrace (T i)) :
    IntegralTrace (fun k => ∑ i ∈ s, T i k) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

end IntegralTrace

end

section

variable {p : ℕ} [Fact p.Prime]

theorem margin_hankel {S : ℝ} (hS : 4 < S) {L m : ℕ} (hm : 56*L < m) :
    ((m:ℝ)+1)*(S^13)^m * ((S^14)^L)^2 < (S^14)^m := by
  have hs : 1 < S := by linarith
  have h2 : (m:ℝ)+1 ≤ 2^m := by
    have h : m+1 ≤ 2^m := Nat.lt_two_pow_self
    exact_mod_cast h
  have h4 : ((m:ℝ)+1)^2 < S^m := by
    refine (pow_le_pow_left₀ (by positivity) h2 2).trans_lt ?_
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_lt_pow_left₀ (by norm_num; linarith) (by norm_num) (by omega)
  have hmain : ((m:ℝ)+1)*((S^14)^L)^2 < S^m := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]
    refine (mul_lt_mul_of_pos_right h4 (by positivity : 0 < S^(14*(L*(2*2))))).trans_le ?_
    rw [← pow_add,← pow_mul]
    exact pow_le_pow_right₀ hs.le (by omega)
  rw [mul_right_comm]
  refine (mul_lt_mul_of_pos_right hmain (by positivity : 0 < (S^13)^m)).trans_eq ?_
  rw [← mul_pow,← pow_succ']

theorem quantitative_expansion {T : ℕ → ℤ} (ht : IntegralTrace T)
    {S : ℝ} (hS : 4 < S) {L : ℕ} (ha : ∀ i, 1 ≤ i → |(T i:ℝ)| ≤ (S^13)^i)
    (hp : capped (fun i => (T i : ℂ_[p])) (S^14) ((S^14)^L)) :
    expansion (fun i => (T i:ℝ)) (2 * ((56:ℝ)*L+1)) := by
  obtain ⟨a,he⟩ := ht
  have h0 : (a 0:ℚ) = 1 := by
    have h := he.1
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_mk] at h
  have hf : ∀ n, |(a n:ℝ)| ≤ (S^13)^n := by
    intro n
    simpa only [PowerSeries.coeff_mk,Rat.cast_intCast] using arch_zeta he ha n
  have hz : IsZeta (fun i => (T i : ℂ_[p])) (PowerSeries.mk (fun k => (a k : ℂ_[p]))) := by
    have h := he.map (algebraMap ℚ ℂ_[p])
    have hx : PowerSeries.map (algebraMap ℚ ℂ_[p]) (PowerSeries.mk (fun n => (a n : ℚ))) =
        PowerSeries.mk (fun n => (a n : ℂ_[p])) := by
      ext n
      rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,PowerSeries.coeff_mk,map_intCast]
    simpa only [hx,map_intCast] using h
  have hs : 0 < S := by linarith
  have hd (m : ℕ) (hm : 56*L+1 ≤ m) :
      (hankelMatrix (fun i => (a i : ℚ)) m).det = 0 := by
    apply hankel_zero (p:=p) (by positivity) hf (by positivity) (margin_hankel hS hm)
    simpa only [PowerSeries.coeff_mk] using hp.hankel (by positivity) hz m
  obtain ⟨P,Q,hQ,hP,hq,h⟩ := rational_degree h0 hd
  apply (expansion_of_integer_zeta he hQ h).mono
  exact_mod_cast (show P.natDegree+Q.natDegree ≤ 2*(56*L+1) by omega)

end

end

section
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical ComplexConjugate

variable {K L : Type} [Field K] [Field L] {m n k D : ℕ}
variable [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]

def apZ (n : ℕ) (g a : K[X]) (s : ℕ) : ℤ := ⌊liftedAP p n g a s⌋

theorem integer_quad {g : K[X]} (hg : g.Monic) (hm : 1 ≤ g.natDegree) (hn : g.natDegree ≤ n)
    (a : K[X]) (k : ℕ) :
    ∃ T : ℕ → ℤ, IntegralTrace T ∧ ∀ s, 1 ≤ s → liftedCount p n g a k s = (T s : ℝ) := by
  obtain ⟨d,_,hc⟩ := FiniteField.card K p
  have hd : 1 ≤ (d : ℕ) := d.pos
  let e := FiniteField.ringEquivOfCardEq (K:=K) (K':=FExt p d 1)
    (by rw [hc,Dwork.card_fqSubfield p d 1 hd le_rfl,mul_one])
  let m := g.natDegree
  let D := n - m
  have he : m + D = n := Nat.add_sub_of_le hn
  rw [← he]
  let P := quadPoly D (m+D) k g (a % g)
  refine ⟨geoCount (fun i => (P i).map e.toRingHom),integral_zeta (geo_orbits _ hd),?_⟩
  intro s hs
  let _ : NeZero s := ⟨by omega⟩
  let L := FiniteField.Extension K p s
  let _ := Fintype.ofFinite L
  let f := algebraMap K L
  have ha := Polynomial.natDegree_mod_lt a (show g.natDegree ≠ 0 by omega)
  have hq := quad_solution_card hg (rfl : g.natDegree = m) ha (show 1 ≤ m+D by omega) f k
  rw [Polynomial.map_mod,quadratic_mod] at hq
  rw [geoCount_extension hd e P,Int.cast_natCast]
  unfold P
  rw [hq,liftedCount_eq]

theorem integer_ap {g : K[X]} (hg : g.Monic) (hm : 1 ≤ g.natDegree) (hn : g.natDegree ≤ n)
    (a : K[X]) : IntegralTrace (apZ p n g a) ∧
      ∀ s, 1 ≤ s → (apZ p n g a s : ℝ) = liftedAP p n g a s := by
  choose T ht he using integer_quad p hg hm hn a
  let q : ℤ := Fintype.card K
  let W (k s : ℕ) := ((n-k:ℕ):ℤ) * T k s - ((n-k-1:ℕ):ℤ) * (q^s*T k s)
  have hw (k) : IntegralTrace (W k) :=
    ((ht k).multiple _).sub (((ht k).twist q).multiple _)
  have hx (s : ℕ) (hs : 1 ≤ s) :
      liftedAP p n g a s = ((∑ k ∈ range n, W k s : ℤ):ℝ) := by
    rw [liftedAP_quadratic p (hm.trans hn) _ _ s hs,Int.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : 1 ≤ n-k := by have := mem_range.mp hk; omega
    rw [he k s hs]
    simp only [unitWeight,W,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_pow,q,
      Nat.cast_sub hk',Nat.cast_one]
    ring
  have hy (s : ℕ) (hs : 1 ≤ s) : apZ p n g a s = ∑ k ∈ range n, W k s := by
    rw [apZ,hx _ hs,Int.floor_intCast]
  exact ⟨(IntegralTrace.sum _ W (fun i _ => hw i)).congr hy,
    fun s hs => by rw [hy s hs,hx s hs]⟩

end

end TgfqtShortProof
