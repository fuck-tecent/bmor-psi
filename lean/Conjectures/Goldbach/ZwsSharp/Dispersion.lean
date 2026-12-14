import Conjectures.Goldbach.ZwsSharp.DispersionSmall

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: DispersionLift, DispersionReindex, Dispersion. Grouped and scoped for this proof. -/
/- DispersionLift.lean -/
section
noncomputable section
namespace SpectralChen.Mixed
open Finset Real LargeSieve SpectralChen.Matrix DirichletCharacter
open scoped Classical ComplexConjugate

variable {N q d : ℕ} {Z : ℝ} {b : Band}

def qTerm (N d : ℕ) (χ : DirichletCharacter ℂ q) :=
  χ d * ∑ u ∈ quotientInterval N d with u.Coprime N, χ u

def qBand (b : Band) (N : ℕ) (Z : ℝ) (χ : DirichletCharacter ℂ q) :=
  ∑ d ∈ longSet b N Z, (b.cf N d:ℂ) * qTerm N d χ

theorem inter_count (hN : 0 < N) (hd : 0 < d) (hdN : d.Coprime N) (q : ℕ) :
    intersections N d q =
    ((quotientInterval N d).filter (fun u => u.Coprime N ∧ q ∣ N-d*u)).card := by
  unfold intersections
  symm
  refine card_bij (fun u _ => d*u) ?_ ?_ ?_
  · intro u hu
    obtain ⟨hw,hc,hq⟩ := mem_filter.mp hu
    obtain ⟨h₁,h₂⟩ := (window_iff hN hd u).mp hw
    exact mem_filter.mpr ⟨mem_center.mpr ⟨by omega,h₁,h₂,hdN.mul_left hc⟩,
      dvd_mul_right _ _,hq⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  · intro m hm
    obtain ⟨hc,hv,hq⟩ := mem_filter.mp hm
    obtain ⟨_,h₁,h₂,h₃⟩ := mem_center.mp hc
    obtain ⟨u,rfl⟩ := hv
    exact ⟨u,mem_filter.mpr ⟨(window_iff hN hd u).mpr ⟨h₁,h₂⟩,
      (Nat.coprime_mul_iff_left.mp h₃).2,hq⟩,rfl⟩

theorem inter_orthogonal [NeZero q] (hN : 0 < N) (hd : 0 < d)
    (hdN : d.Coprime N) (hqN : q.Coprime N) :
    (intersections N d q:ℂ) * q.totient =
      ∑ χ : DirichletCharacter ℂ q, conj (χ N) * qTerm N d χ := by
  rw [inter_count hN hd hdN q]
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hqN.symm
  simp only [qTerm, mul_sum]
  rw [sum_comm]
  let s := (quotientInterval N d).filter (fun u => u.Coprime N)
  have he : (quotientInterval N d).filter (fun u => u.Coprime N ∧ q ∣ N-d*u) =
    s.filter (fun u => q ∣ N-d*u) := by ext; simp [s,and_assoc]
  rw [he, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun i hi => ?_
  have hw := (window_iff hN hd i).mp (mem_filter.mp hi).1
  have hle : d*i ≤ N := by have := hw.2; omega
  have hh : (N:ZMod q) = ((d*i:ℕ):ZMod q) ↔ q ∣ N-d*i := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, sub_eq_zero]
  simp_rw [← map_mul, ← Nat.cast_mul]
  rw [char_delta hu]
  simp only [hh]

theorem principal_count [NeZero q] (hdq : d.Coprime q) :
    qTerm N d (1 : DirichletCharacter ℂ q) =
    (((quotientInterval N d).filter (fun u => u.Coprime (N*q))).card : ℂ) := by
  have hv (u : ℕ) : (1 : DirichletCharacter ℂ q) u = if u.Coprime q then 1 else 0 := by
    by_cases h : u.Coprime q
    · rw [ite_eq_left h]
      exact MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h)
    · rw [ite_eq_right h, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h)]
  rw [qTerm, hv d, ite_eq_left hdq, one_mul]
  simp_rw [hv]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter]
  simp [Nat.coprime_mul_iff_right]

theorem one_on_unit (hqN : q.Coprime N) :
    (1 : DirichletCharacter ℂ q) N = 1 :=
  MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hqN.symm)

theorem principal_bound (p : Prepared b N Z) (hd : d ∈ b.mods N)
    (hq : q ∈ moduli N) [NeZero q] :
    ‖qTerm N d (1 : DirichletCharacter ℂ q) / q.totient - expected N d q‖ ≤
      4*Z^2/q.totient := by
  have hz := p.pos
  have hq' := mem_Icc.mp (mem_filter.mp hq).1
  by_cases hv : d.Coprime q
  · rw [principal_count hv, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (principal_error p.npos (Band.mem.mp hd).1.1 hq'.1
      (mem_filter.mp hq).2.1 hv).trans ?_
    have h : tau (N*q) ≤ Z^2 := (tau_mul _ _).trans (by
      rw [sq]; exact mul_le_mul p.tauN (p.ht q hq'.1 hq'.2) (tau_nonneg _) hz.le)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num))
      (by positivity)
  · rw [qTerm, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hv),
      (both_zero hv).2]
    simp
    positivity

theorem qBand_induced {r h : ℕ} (he : q = r*h) (ξ : DirichletCharacter ℂ r) :
    qBand b N Z (changeLevel (show r ∣ q from ⟨h,he⟩) ξ) =
    primitiveBand b N h (longSet b N Z) r ξ := by
  unfold qBand primitiveBand productWindow
  refine sum_congr rfl fun d _ => ?_
  rw [qTerm, induced_nat ξ he]
  have hu : (∑ u ∈ quotientInterval N d with u.Coprime N,
      changeLevel (show r ∣ q from ⟨h,he⟩) ξ u) =
      twisted (Ioc (lo N d) (hi N d)) (cutRight N h) ξ := by
    rw [sum_filter, twisted]
    refine sum_congr rfl fun u _ => ?_
    rw [induced_nat ξ he, cutRight]
    by_cases hu : u.Coprime N <;> by_cases hv : u.Coprime h <;>
      simp [Nat.coprime_mul_iff_right, hu, hv]
    rw [ite_eq_left hu, ite_eq_left hv, ite_eq_left (And.intro hu hv)]
  rw [hu, cutLeft]
  split <;> simp [mul_assoc]

def principalGap (N d q : ℕ) :=
  qTerm N d (1 : DirichletCharacter ℂ q) / q.totient - expected N d q

def remainder (b : Band) (N : ℕ) (Z : ℝ) (q : ℕ) [NeZero q] :=
  (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
    conj (χ N) * qBand b N Z χ) / q.totient

theorem one_split [NeZero q] (hN : 0 < N) (hd : 0 < d)
    (hdN : d.Coprime N) (hqN : q.Coprime N) :
    (intersections N d q : ℂ) - expected N d q =
    principalGap N d q + (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
      conj (χ N) * qTerm N d χ)/q.totient := by
  have ht : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hh := inter_orthogonal hN hd hdN hqN
  rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ q)),
    one_on_unit hqN, map_one, one_mul] at hh
  unfold principalGap
  rw [(eq_div_iff ht).mpr hh,add_div]
  ring

def bandPart (b : Band) (N q : ℕ) (s : Finset ℕ) :=
  ∑ d ∈ s, b.cf N d * ((intersections N d q : ℝ)-expected N d q)

theorem band_split [NeZero q] (hN : 0 < N) (hqN : q.Coprime N) :
    (bandPart b N q (longSet b N Z):ℂ) =
      (∑ d ∈ longSet b N Z, (b.cf N d : ℂ) * principalGap N d q) +
        remainder b N Z q := by
  rw [bandPart, Complex.ofReal_sum, remainder]
  simp only [qBand, mul_sum]
  rw [sum_comm (s:=(univ : Finset (DirichletCharacter ℂ q)).erase 1),
    sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hh := Band.mem.mp (long_sub b N Z hd)
  rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
    one_split hN hh.1.1 hh.2.2.1 hqN, mul_add, ← mul_div_assoc, mul_sum]
  congr 2
  exact sum_congr rfl fun χ _ => mul_left_comm _ _ _

end SpectralChen.Mixed
end
end


/- DispersionReindex.lean -/
section
noncomputable section
namespace SpectralChen.Mixed
open Finset Real LargeSieve SpectralChen.Matrix DirichletCharacter
open scoped Classical ComplexConjugate
variable {N q : ℕ} {Z : ℝ} {b : Band}

def pairCost (b : Band) (N : ℕ) (Z : ℝ) (h : ℕ) (r : ℕ+) :=
  (∑ ξ ∈ primitiveChars r, ‖primitiveBand b N h (longSet b N Z) r ξ‖) /
      (h*(r:ℕ)).totient

def modulusCost (b : Band) (N : ℕ) (Z : ℝ) (q : ℕ) :=
  ∑ r ∈ q.divisors.attach with 1 < r.val,
    pairCost b N Z (q/r.val) ⟨r.val,Nat.pos_of_mem_divisors r.property⟩

theorem remainder_bound [NeZero q] (b : Band) (N : ℕ) (Z : ℝ) :
    ‖remainder b N Z q‖ ≤ modulusCost b N Z q := by
  rw [remainder, norm_div, Complex.norm_natCast]
  refine le_trans (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)) ?_
  rw [← filter_ne' univ 1, sum_filter, conductor_sum, sum_div, modulusCost, sum_filter]
  refine sum_le_sum fun r _ => ?_
  have hd := Nat.dvd_of_mem_divisors r.property
  have hp := Nat.pos_of_mem_divisors r.property
  by_cases hr : 1 < r.val
  · rw [ite_eq_left hr]
    unfold pairCost
    change _ ≤ (∑ ξ ∈ primitiveChars r.val,
      ‖primitiveBand b N (q/r.val) (longSet b N Z) r.val ξ‖) / (q/r.val*r.val).totient
    rw [Nat.div_mul_cancel hd]
    refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
    intro ξ hξ
    have hne : changeLevel hd ξ ≠ 1 := by
      intro he
      have hh := induced_conductor ξ (mem_filter.mp hξ).2 hd
      rw [he,conductor_one] at hh
      exact hr.ne hh
    rw [ite_eq_left hne, norm_mul, RCLike.norm_conj,
      qBand_induced (Nat.mul_div_cancel' hd).symm]
    exact mul_le_of_le_one_left (norm_nonneg _) ((changeLevel hd ξ).norm_le_one _)
  · rw [ite_eq_right hr, sum_eq_zero, zero_div]
    intro ξ hξ
    have he : changeLevel hd ξ = 1 := by
      rw [eq_one_iff_conductor_eq_one, induced_conductor ξ (mem_filter.mp hξ).2 hd]
      omega
    simp [he]

abbrev Occurrence := Σ q : ℕ, {r // r ∈ q.divisors}

def occurrences (N : ℕ) : Finset Occurrence :=
  (moduli N).sigma (fun q => q.divisors.attach.filter (fun r => 1 < r.val))

def separate (x : Occurrence) : ℕ × ℕ+ :=
  (x.1/x.2.val,⟨x.2.val,Nat.pos_of_mem_divisors x.2.property⟩)

theorem separate_mul (x : Occurrence) : (separate x).1 * ((separate x).2:ℕ) = x.1 :=
  Nat.div_mul_cancel (Nat.dvd_of_mem_divisors x.2.property)

theorem separate_injective : Function.Injective separate := by
  intro x y he
  have hq : x.1 = y.1 := by rw [← separate_mul x, ← separate_mul y, he]
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  change a = c at hq
  subst c
  have hd : b.val = d.val := congrArg (fun z : ℕ × ℕ+ => (z.2:ℕ)) he
  exact congrArg (Sigma.mk a) (Subtype.ext hd)

def conductors (N : ℕ) := (occurrences N).image fun x => (separate x).2

theorem occurrence_bounds (p : Prepared b N Z) {x : Occurrence} (hx : x ∈ occurrences N) :
    (separate x).1 ∈ Icc 1 N ∧ 1 < ((separate x).2:ℕ) ∧
    ((separate x).2:ℕ) ≤ N ∧ Z^80*(((separate x).2:ℕ):ℝ)^2 ≤ N := by
  obtain ⟨hq,hr⟩ := mem_sigma.mp hx
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have he := Nat.dvd_of_mem_divisors x.2.property
  have h₃ := Nat.le_of_dvd h₁ he
  refine ⟨mem_Icc.mpr ⟨Nat.div_pos h₃ (separate x).2.pos,
    (Nat.div_le_self _ _).trans h₂⟩,(mem_filter.mp hr).2,h₃.trans h₂,?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr h₃) 2) (by positivity)).trans (p.hR _ hq)

theorem total_cost (p : Prepared b N Z) :
    (∑ q ∈ moduli N, modulusCost b N Z q) ≤ 321*N/Z^35 := by
  have hz := p.pos
  let G (z : ℕ × ℕ+) := pairCost b N Z z.1 z.2
  have hr : ∀ r ∈ conductors N, 1 < (r:ℕ) ∧ (r:ℕ) ≤ N ∧
      Z^80*((r:ℕ):ℝ)^2 ≤ N := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact (occurrence_bounds p hx).2
  calc
    _ = ∑ x ∈ occurrences N, G (separate x) := by rw [occurrences, sum_sigma]; rfl
    _ ≤ ∑ z ∈ Icc 1 N ×ˢ conductors N, G z := by
      apply sum_le_sum_of_injOn separate separate_injective.injOn
      · intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact mem_product.mpr ⟨(occurrence_bounds p hx).1,mem_image_of_mem _ hx⟩
      · exact fun _ _ => le_rfl
      · intro z _ _
        unfold G pairCost
        positivity
    _ ≤ ∑ h ∈ Icc 1 N, (1/(h.totient:ℝ)) * (321*N/Z^36) := by
      rw [sum_product]
      exact sum_le_sum fun h hh => all_cost p hh hr
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right p.harmonic (by positivity :
        0 ≤ 321*N/Z^36)).trans_eq (by field_simp)

end SpectralChen.Mixed
end
end


/- Dispersion.lean -/
section
noncomputable section
namespace SpectralChen.Mixed
open Finset Real LargeSieve SpectralChen.Matrix Filter
open scoped Classical Topology



variable {N q : ℕ} {Z : ℝ} {b : Band}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem short_error (p : Prepared b N Z) (hq : q ∈ moduli N) :
    |bandPart b N q (shortSet b N Z)| ≤ 4*Z^82 := by
  have hz := p.pos
  have hc : ((shortSet b N Z).card:ℝ) ≤ Z^80 :=
    card_real _ (by positivity) (fun i hi =>
      ⟨(Band.mem.mp (short_sub b N Z hi)).1.1,(mem_filter.mp hi).2.le⟩)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ shortSet b N Z, Z*(4*Z) := by
      refine sum_le_sum fun i hi => ?_
      have hd := short_sub b N Z hi
      have ht := Band.mem.mp hd
      rw [abs_mul]
      exact mul_le_mul (p.hA _ hd) ((inter_error p.npos ht.1.1
        (mem_Icc.mp (mem_filter.mp hq).1).1 ht.2.2.1 (mem_filter.mp hq).2.1).trans
        (mul_le_mul_of_nonneg_left p.tauN (by norm_num))) (abs_nonneg _) hz.le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ Z*(4*Z))).trans_eq (by ring)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem long_error (p : Prepared b N Z) (hq : q ∈ moduli N) :
    |bandPart b N q (longSet b N Z)| ≤
      1/(q.totient:ℝ) * (4*N/Z^397) + modulusCost b N Z q := by
  have hz := p.pos
  have hp : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
  let _ : NeZero q := ⟨hp.ne'⟩
  have ht : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
  rw [← Real.norm_eq_abs, ← Complex.norm_real,
    band_split p.npos (mem_filter.mp hq).2.1]
  refine (norm_add_le _ _).trans (add_le_add ?_ (remainder_bound b N Z))
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ longSet b N Z, Z*(4*Z^2/q.totient) := by
      refine sum_le_sum fun i hi => ?_
      have hd := long_sub b N Z hi
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (p.hA _ hd) (principal_bound p hd hq) (norm_nonneg _) hz.le
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (long_card p) (by positivity :
        0 ≤ Z*(4*Z^2/q.totient))).trans_eq ?_
      field_simp

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem one_modulus (p : Prepared b N Z) (hq : q ∈ moduli N) :
    |longDiscrepancy b N q| ≤ 4*Z^82 +
      1/(q.totient:ℝ) * (4*N/Z^397) + modulusCost b N Z q := by
  have he : longDiscrepancy b N q =
      bandPart b N q (shortSet b N Z) + bandPart b N q (longSet b N Z) :=
    (sum_filter_add_sum_filter_not (b.mods N) (fun d : ℕ => (d:ℝ) < Z^80) _).symm
  rw [he,add_assoc]
  exact (abs_add_le _ _).trans (add_le_add (short_error p hq) (long_error p hq))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem summed_error (p : Prepared b N Z) :
    (∑ q ∈ moduli N, |longDiscrepancy b N q|) ≤ 329*N/Z^35 := by
  have hz := p.pos
  have hc : ((moduli N).card:ℝ) ≤ N/Z^160 := by
    refine card_real _ (by positivity) fun q hq => ?_
    exact ⟨(mem_Icc.mp (mem_filter.mp hq).1).1,(le_div_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact p.hQ q hq)⟩
  have ht : (∑ q ∈ moduli N, 1/(q.totient:ℝ)) ≤ Z :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
      p.harmonic
  refine (sum_le_sum (fun q hq => one_modulus p hq)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul]
  have h₁ : ((moduli N).card:ℝ)*(4*Z^82) ≤ 4*N/Z^35 := by
    refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4*Z^82)).trans ?_
    calc
      _ = 4*N/Z^78 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ p.one (by decide))
  have h₂ : (∑ q ∈ moduli N, 1/(q.totient:ℝ))*(4*N/Z^397) ≤ 4*N/Z^35 := by
    refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 4*N/Z^397)).trans ?_
    calc
      _ = 4*N/Z^396 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ p.one (by decide))
  exact (add_le_add (add_le_add h₁ h₂) (total_cost p)).trans_eq (by ring)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem normalized_error (p : Prepared b N Z) :
    |normError (longDiscrepancy b) N| ≤ 658/Z^32 := by
  have hz := p.pos
  have hn := p.hn
  have hp : 0 < (N:ℝ) := by positivity
  have hH := H_pos hn
  have hlog := log_nonneg (show 1 ≤ (N:ℝ) by norm_cast; omega)
  have hlog' : (log N)^2 ≤ Z := (pow_le_pow_left₀ hlog (by linarith :
    log N ≤ 1+log N) 2).trans p.hsum
  unfold normError
  rw [abs_of_nonneg (by positivity)]
  have hg : (∑ q ∈ moduli N, (q.divisors.card:ℝ)^2 * |longDiscrepancy b N q|) ≤
      Z^2*(329*N/Z^35) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (summed_error p) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (tau_nonneg q) (p.ht q h₁ h₂) 2)
      (abs_nonneg _)
  have ht : (N:ℝ)/(2*Z) ≤ H N := by
    have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
    unfold H scale
    exact div_le_div₀ (by have := singularSeries_pos N; positivity)
      (le_mul_of_one_le_left hp.le (singularSeries_lower N)) (by positivity)
      (mul_le_mul_of_nonneg_left hlog' (by norm_num))
  exact (div_le_div₀ (by positivity) hg (by positivity) ht).trans_eq
    (by field_simp; ring)

end SpectralChen.Mixed

namespace SpectralChen.Matrix
open Filter Mixed
open scoped Topology

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem dispersion_power (b : Band) (hb : b.size ≤ 4/5) :
    ∀ᶠ N : ℕ in atTop, (∑ q ∈ moduli N, |longDiscrepancy b N q|) ≤
      329*(N:ℝ)^(1-exponent*35) := by
  filter_upwards [prepared_eventually b hb] with N p
  have hp : 0 < (N:ℝ) := by exact_mod_cast p.npos
  refine (summed_error p).trans_eq ?_
  rw [Real.rpow_sub hp, Real.rpow_one, Real.rpow_mul hp.le,
    show (35:ℝ) = ((35:ℕ):ℝ) by norm_num, Real.rpow_natCast, mul_div_assoc]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem dispersion_of_size (b : Band) (hb : b.size ≤ 4/5) : Dispersion b := by
  have hl := ((tendsto_rpow_atTop exponent_pos).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).atTop_pow₀ (by decide : (32:ℕ) ≠ 0)
  have hu := tendsto_const_nhds (x:=(658:ℝ)) |>.div_atTop hl
  have he : evenInfinity ≤ (atTop : Filter ℕ) := inf_le_left
  exact bounded_zero (hu.mono_left he)
    ((prepared_eventually b hb).filter_mono he |>.mono fun _ hp => normalized_error hp)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem two_divisor_power (a b : Band) (ha : a.size ≤ 4/5)
    (hb : b.size ≤ 1/2 - Wave.gap) :
    ∀ᶠ N : ℕ in atTop,
      |H N * bracket a.weight b.weight N -
        ((N.totient:ℝ)/2 *
          ∑ q ∈ b.mods N, ∑ l ∈ a.mods N,
            if l.Coprime q then a.cf N l * b.cf N q / (l*(q:ℝ)) else 0)| ≤
        329*(N:ℝ)^(1-exponent*34) := by
  filter_upwards [dispersion_power a ha, LargeSieve.cf_subpower b exponent_pos,
    eventually_ge_atTop 2] with N h hcf hN
  have ht := H_pos hN
  have hp : 0 < (N:ℝ) := by positivity
  rw [two_split, double_kernel_eq, response, mul_add, mul_div_cancel₀ _ ht.ne',
    mul_div_cancel₀ _ ht.ne', add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ (N:ℝ)^exponent * ∑ q ∈ b.mods N, |longDiscrepancy a N q| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hcf q hq) (abs_nonneg _)
    _ ≤ (N:ℝ)^exponent * (329*(N:ℝ)^(1-exponent*35)) :=
      mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg (sub_moduli hb N)
          (fun _ _ _ => abs_nonneg _)).trans h) (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hp]
      congr 2
      ring

end SpectralChen.Matrix
end
end
