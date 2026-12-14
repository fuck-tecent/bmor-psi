import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjRays

/- ProjRamUnit -/
section SourceProjRamUnit

/- The gcd-fibre bijection and expansion by primitive classes below adapt
   Droll et al., goldbach-frontier, MajorArcGRHAux.lean, revision
   b9a1090c996159da138958e0939535a836e49d63 (Apache-2.0).
   We allow general frequencies, including zero, and retain the fibre sizes. -/

namespace WangSieve.Ram

open Finset
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

lemma sum_mod_range (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    (∑ a ∈ range q, f a) = ∑ a : ZMod q, f a := by
  refine sum_nbij' (fun a : ℕ => (a : ZMod q)) ZMod.val (fun _ _ => mem_univ _)
    (fun a _ => mem_range.mpr (ZMod.val_lt a))
    (fun _ ha => ZMod.val_natCast_of_lt (mem_range.mp ha))
    (fun a _ => ZMod.natCast_zmod_val a) (fun _ _ => rfl)

lemma sum_fiber_scale {A : Type*} [AddCommMonoid A] (d m : ℕ) (hd : 0 < d)
    (f : ℕ → A) :
    ∑ c ∈ (range (d * m)).filter (fun c => (d * m).gcd c = d), f c =
      ∑ b ∈ (range m).filter (fun b => b.Coprime m), f (d*b) := by
  refine Finset.sum_nbij' (fun c => c / d) (fun b => d * b) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨hlt, hg⟩ := Finset.mem_filter.mp hc
    have hlt' := Finset.mem_range.mp hlt
    have hdc : d ∣ c := by
      have := Nat.gcd_dvd_right (d * m) c
      rwa [hg] at this
    obtain ⟨c', rfl⟩ := hdc
    rw [Nat.gcd_mul_left] at hg
    have hg' : m.gcd c' = 1 := Nat.eq_of_mul_eq_mul_left hd (by rw [hg, mul_one])
    have hc' : c' < m := lt_of_mul_lt_mul_left hlt' (Nat.zero_le d)
    show d * c' / d ∈ (range m).filter (fun b => b.Coprime m)
    rw [Nat.mul_div_cancel_left c' hd]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc', Nat.Coprime.symm hg'⟩
  · intro b hb
    obtain ⟨hlt, hcop⟩ := Finset.mem_filter.mp hb
    have hlt' := Finset.mem_range.mp hlt
    have hg : m.gcd b = 1 := Nat.Coprime.symm hcop
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (mul_lt_mul_of_pos_left hlt' hd), ?_⟩
    rw [Nat.gcd_mul_left, hg, mul_one]
  · intro c hc
    obtain ⟨_, hg⟩ := Finset.mem_filter.mp hc
    have hdc : d ∣ c := by
      have := Nat.gcd_dvd_right (d * m) c
      rwa [hg] at this
    exact Nat.mul_div_cancel' hdc
  · intro b _
    exact Nat.mul_div_cancel_left b hd
  · intro c hc
    obtain ⟨_, hg⟩ := Finset.mem_filter.mp hc
    have hdc : d ∣ c := by
      have := Nat.gcd_dvd_right (d * m) c
      rwa [hg] at this
    rw [Nat.mul_div_cancel' hdc]

def wave (z n a : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a:ℂ)*z) / n)

lemma wave_eq (z n a : ℕ) [NeZero n] :
    wave z n a = ZMod.stdAddChar ((a : ZMod n) * (z : ZMod n)) := by
  have h := ZMod.stdAddChar_coe (N := n) ((a*z:ℕ):ℤ)
  simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast] at h
  exact h.symm

def raw (z n : ℕ) : ℂ :=
  ∑ b ∈ (range n).filter (fun b => b.Coprime n), wave z n b

lemma raw_units (z n : ℕ) [NeZero n] :
    (∑ y : (ZMod n)ˣ, ZMod.stdAddChar ((y:ZMod n)*(z:ZMod n))) = raw z n := by
  unfold raw
  refine Finset.sum_bij (fun y _ => (y : ZMod n).val) ?_ ?_ ?_ ?_
  · intro y _
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime y⟩
  · intro y₁ _ y₂ _ h
    exact Units.ext (ZMod.val_injective n h)
  · intro b hb
    obtain ⟨hlt, hcop⟩ := Finset.mem_filter.mp hb
    refine ⟨ZMod.unitOfCoprime b hcop, Finset.mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (Finset.mem_range.mp hlt)]
  · intro y _
    rw [wave_eq, ZMod.natCast_zmod_val]

lemma sum_wave (z n : ℕ) (hn : 0 < n) :
    (∑ c ∈ range n, wave z n c) = if n ∣ z then (n : ℂ) else 0 := by
  let : NeZero n := ⟨hn.ne'⟩
  simp_rw [wave_eq]
  rw [sum_mod_range n (fun a => ZMod.stdAddChar (a * (z:ZMod n))),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n),ZMod.card]
  simp only [ZMod.natCast_eq_zero_iff]
  split_ifs <;> simp

lemma raw_sum_divisors (z n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, raw z d) = if n ∣ z then (n:ℂ) else 0 := by
  have h1 : ∑ c ∈ range n, wave z n c =
      ∑ d ∈ n.divisors, ∑ c ∈ (range n).filter (fun c => n.gcd c = d), wave z n c :=
    (Finset.sum_fiberwise_of_maps_to (g := fun c => n.gcd c) (t := n.divisors)
      (fun c _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n c, hn.ne'⟩) _).symm
  have h2 : ∀ d ∈ n.divisors,
      ∑ c ∈ (range n).filter (fun c => n.gcd c = d), wave z n c = raw z (n / d) := by
    intro d hd
    obtain ⟨m, rfl⟩ := (Nat.mem_divisors.mp hd).1
    have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
    have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
    rw [Nat.mul_div_cancel_left m hd0, sum_fiber_scale d m hd0, raw]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    unfold wave
    congr 1
    push_cast
    have hdC : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
    have hmC : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
    field_simp
  rw [← sum_wave z n hn, h1, Finset.sum_congr rfl h2, Nat.sum_div_divisors]

theorem units_expansion (z n : ℕ) [NeZero n] :
    (∑ y : (ZMod n)ˣ, ZMod.stdAddChar ((y:ZMod n) * (z:ZMod n))) =
      ∑ d ∈ n.divisors, (μ (n/d):ℂ) * (if d ∣ z then (d:ℂ) else 0) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := raw z)
    (g := fun d => if d ∣ z then (d:ℂ) else 0)).mp (raw_sum_divisors z) n (NeZero.pos n)
  rw [raw_units,← h, Nat.sum_divisorsAntidiagonal'
    (fun i j => (μ i:ℂ) * (if j ∣ z then (j:ℂ) else 0))]

end

end WangSieve.Ram

end SourceProjRamUnit

/- ProjRamSplit -/
section SourceProjRamSplit

namespace WangSieve.Ram

open Finset RPoint
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

lemma selector_eq (m d b : ℕ) (hb : 0 < b) :
    ramSel m d b = if (b*d).gcd m = b then 1 else 0 := by
  have he : (b ∣ m ∧ (m/b).Coprime d) ↔ (b*d).gcd m = b := by
    constructor
    · rintro ⟨⟨k,rfl⟩,hk⟩
      rw [Nat.mul_div_cancel_left k hb] at hk
      rw [Nat.gcd_mul_left, show d.gcd k = 1 from hk.symm, mul_one]
    · intro hg
      have hd := Nat.gcd_dvd_right (b*d) m
      rw [hg] at hd
      obtain ⟨k,rfl⟩ := hd
      rw [Nat.gcd_mul_left] at hg
      refine ⟨dvd_mul_right _ _, ?_⟩
      rw [Nat.mul_div_cancel_left k hb]
      exact Nat.Coprime.symm (Nat.eq_of_mul_eq_mul_left hb (by rw [hg, mul_one]))
  unfold ramSel
  simp only [he]

lemma split_dvd {r : ℕ} (hr : 0 < r) (m z : ℕ) :
    r ∣ m*z ↔ r / r.gcd m ∣ z := by
  have hg : 0 < r.gcd m := Nat.gcd_pos_of_pos_left m hr
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have he : r ∣ m*z ↔ r / r.gcd m ∣ (m / r.gcd m)*z := by
    symm
    rw [← Nat.mul_dvd_mul_iff_left hg, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left r m),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right r m)]
  exact he.trans ⟨hc.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩

lemma sum_reindex (q : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ r ∈ q.divisors, ∑ b ∈ r.divisors, f r b) =
      ∑ d ∈ q.divisors, ∑ b ∈ (q/d).divisors, f (d*b) b := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine sum_nbij' (fun p => ⟨p.1 / p.2, p.2⟩) (fun p => ⟨p.1*p.2,p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r,b⟩ hp
    obtain ⟨hr,hb⟩ := mem_sigma.mp hp
    obtain ⟨hrq,hq⟩ := Nat.mem_divisors.mp hr
    obtain ⟨hbr,hr0⟩ := Nat.mem_divisors.mp hb
    have hd : r/b ∣ q := (Nat.div_dvd_of_dvd hbr).trans hrq
    refine mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hq⟩,Nat.mem_divisors.mpr ⟨?_,?_⟩⟩
    · exact (Nat.dvd_div_iff_mul_dvd hd).mpr (by rw [Nat.div_mul_cancel hbr]; exact hrq)
    · exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hd)
        (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hq))).ne'
  · rintro ⟨d,b⟩ hp
    obtain ⟨hd,hb⟩ := mem_sigma.mp hp
    obtain ⟨hdq,hq⟩ := Nat.mem_divisors.mp hd
    have hr : d*b ∣ q := (Nat.dvd_div_iff_mul_dvd hdq).mp (Nat.mem_divisors.mp hb).1
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hr,hq⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,(Nat.pos_of_dvd_of_pos hr (Nat.pos_of_ne_zero hq)).ne'⟩⟩
  · rintro ⟨r,b⟩ hp
    have hb : b ∣ r := (Nat.mem_divisors.mp (mem_sigma.mp hp).2).1
    simp only [Nat.div_mul_cancel hb]
  · rintro ⟨d,b⟩ hp
    have hb : 0 < b := Nat.pos_of_mem_divisors (mem_sigma.mp hp).2
    simp only [Nat.mul_div_cancel _ hb]
  · rintro ⟨r,b⟩ hp
    have hb : b ∣ r := (Nat.mem_divisors.mp (mem_sigma.mp hp).2).1
    simp only [Nat.div_mul_cancel hb]

lemma unit_gcd (q r m z : ℕ) (hr : 0 < r) :
    (μ (q/r):ℂ) * (if r ∣ m*z then (r:ℂ) else 0) =
      ∑ b ∈ r.divisors, (μ (q/r):ℂ) * r * (ramSel m (r/b) b:ℂ) *
        (if r/b ∣ z then 1 else 0) := by
  have hg : 0 < r.gcd m := Nat.gcd_pos_of_pos_left m hr
  have hgr := Nat.gcd_dvd_left r m
  rw [Finset.sum_eq_single (r.gcd m)]
  · rw [selector_eq _ _ _ hg, Nat.mul_div_cancel' hgr, ite_eq_left rfl]
    simp only [split_dvd hr m z,Complex.ofReal_one,mul_one]
    split_ifs <;> ring
  · intro b hb hne
    have hb' := Nat.pos_of_mem_divisors hb
    rw [selector_eq _ _ _ hb',Nat.mul_div_cancel' (Nat.mem_divisors.mp hb).1,
      ite_eq_right (Ne.symm hne),Complex.ofReal_zero,mul_zero,zero_mul]
  · exact fun h => False.elim (h (Nat.mem_divisors.mpr ⟨hgr,hr.ne'⟩))

theorem units_split (q m z : ℕ) [NeZero q] :
    (∑ y : (ZMod q)ˣ, ZMod.stdAddChar ((y:ZMod q) * ((m*z:ℕ):ZMod q))) =
      ∑ d ∈ q.divisors, ∑ b ∈ (q/d).divisors,
        (μ (q/(d*b)):ℂ) * ((d*b:ℕ):ℂ) * (ramSel m d b:ℂ) *
          (if d ∣ z then 1 else 0) := by
  rw [units_expansion]
  have hh : ∀ r ∈ q.divisors, (μ (q/r):ℂ) * (if r ∣ m*z then (r:ℂ) else 0) =
      ∑ b ∈ r.divisors, (μ (q/r):ℂ) * r * (ramSel m (r/b) b:ℂ) *
        (if r/b ∣ z then 1 else 0) :=
    fun r hr => unit_gcd q r m z (Nat.pos_of_mem_divisors hr)
  rw [sum_congr rfl hh, sum_reindex q
    (fun r b => (μ (q/r):ℂ) * r * (ramSel m (r/b) b:ℂ) * (if r/b ∣ z then 1 else 0))]
  refine sum_congr rfl fun d _ => sum_congr rfl fun b hb => ?_
  rw [Nat.mul_div_cancel _ (Nat.pos_of_mem_divisors hb)]

end

end WangSieve.Ram

end SourceProjRamSplit

/- ProjRamMean -/
section SourceProjRamMean

namespace WangSieve.Ram

open Finset
open scoped Classical
noncomputable section

lemma selector_cycle (d b : ℕ) (hb : 0 < b) :
    (∑ m ∈ range (b*d), ramSel m d b) = (d.totient:ℝ) := by
  simp_rw [selector_eq _ _ _ hb]
  rw [← sum_filter, sum_fiber_scale b d hb, sum_const, nsmul_eq_mul,
    mul_one,Nat.totient_eq_card_coprime]
  have hh (a : ℕ) : d.Coprime a ↔ a.Coprime d := Nat.coprime_comm
  simp_rw [hh]

lemma selector_blocks (d b : ℕ) (hb : 0 < b) (n : ℕ) :
    (∑ m ∈ range (b*d*n), ramSel m d b) = (n:ℝ) * d.totient := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have he (k : ℕ) : ramSel (b*d*n+k) d b = ramSel k d b := by
      rw [selector_eq _ _ _ hb, selector_eq _ _ _ hb, Nat.add_comm,
        Nat.gcd_comm, Nat.gcd_add_mul_left_left, Nat.gcd_comm]
    simp_rw [he]
    rw [selector_cycle _ _ hb]
    push_cast
    ring

theorem selector_sum (q d b : ℕ) (hd : 0 < d) (hb : 0 < b) (hdb : d*b ∣ q) :
    (∑ m ∈ range q, ramSel m d b) = (q:ℝ)*ramMean d b := by
  rw [mul_comm d b] at hdb
  obtain ⟨n,rfl⟩ := hdb
  rw [selector_blocks d b hb,ramMean]
  push_cast
  field_simp

end

end WangSieve.Ram

end SourceProjRamMean

/- ProjRam -/
section SourceProjRam

namespace WangSieve

open Finset RPoint
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

namespace Ram

variable {q : ℕ} [NeZero q] {F : RPoint q → ℂ}

lemma unit_orbit (h : Layer F) (v : RPoint q) (m : ℕ) :
    (q.totient:ℂ) * fft F (scaleP (m:ZMod q) v) =
      ∑ x : RPoint q, F x * ∑ y : (ZMod q)ˣ,
        ZMod.stdAddChar ((y:ZMod q) * ((m * (crossP v x).val : ℕ) : ZMod q)) := by
  calc
    _ = ∑ y : (ZMod q)ˣ, fft F (scaleP (↑(-y) : ZMod q) (scaleP (m:ZMod q) v)) := by
      simp only [h.fft_invariant, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
    _ = _ := by
      unfold fft
      rw [Finset.sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [crossP_scaleP_right, crossP_scaleP_right, crossP_swap x v, Units.val_neg,
        Nat.cast_mul,ZMod.natCast_zmod_val, mul_neg, neg_mul_neg]

lemma coefficient (q m d b z : ℕ) [NeZero q] (hd : 0 < d) :
    (μ (q/(d*b)):ℂ) * ((d*b:ℕ):ℂ) * (ramSel m d b:ℂ) * (if d ∣ z then 1 else 0) =
      (q.totient:ℂ) * ((ramCoef q d b * ramSel m d b:ℝ):ℂ) / (mass q:ℂ) *
        (congrKernel d (z:ℤ):ℂ) := by
  have hc : ((z:ℤ):ZMod d) = 0 ↔ d ∣ z := by
    rw [Int.cast_natCast,ZMod.natCast_eq_zero_iff]
  unfold congrKernel
  by_cases hz : d ∣ z
  · rw [ite_eq_left hz,ite_eq_left (hc.mpr hz),ramCoef]
    let : NeZero d := ⟨hd.ne'⟩
    have hψ : (psi d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (psi_pos d).ne'
    have hφ : (q.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    rw [show psi q = mass q / q.totient from rfl]
    push_cast
    field_simp [mass_ne q]
  · rw [ite_eq_right hz,ite_eq_right (mt hc.mp hz),Complex.ofReal_zero,mul_zero,mul_zero]

end Ram

/-- Resolve the averaged additive phase by exact gcd and projective dilation. -/
theorem ramanujan_expansion : RamanujanExpansion := by
  intro q _ F h u _ m
  have hφ : (q.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply mul_left_cancel₀ hφ
  rw [Ram.unit_orbit h]
  simp_rw [Ram.units_split, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [meanArc, h.pavg_mul, ← mul_div_assoc, ← mul_div_assoc,
    Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [Ram.coefficient q m d b _ (Nat.pos_of_mem_divisors hd)]
  ring

/-- Averaging over one period leaves the unit orbit on the given line. -/
theorem ramanujan_average : RamanujanAverage := by
  intro q _ F h u hu
  have hq : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  apply mul_left_cancel₀ hq
  rw [← h.sum_fft_line (hu.red_primitive q),
    ← Ram.sum_mod_range q (fun a => fft F (scaleP a (red q u)))]
  simp_rw [ramanujan_expansion q F h u hu]
  symm
  rw [Finset.sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hdb := (Nat.dvd_div_iff_mul_dvd (Nat.mem_divisors.mp hd).1).mp
    (Nat.mem_divisors.mp hb).1
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum,
    Ram.selector_sum q d b (Nat.pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors hb) hdb]
  push_cast
  ring

end

end WangSieve

end SourceProjRam

/- ProjRamError -/
section SourceProjRamError

namespace WangSieve.Ram

open Finset RPoint
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

lemma mobius_sum (d : ℕ) :
    ∑ e ∈ d.divisors, (μ e:ℝ) = if d = 1 then 1 else 0 := by
  have he : (∑ e ∈ d.divisors, μ e : ℤ) = if d = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  exact_mod_cast he

lemma selector_mobius (m d b : ℕ) (hd : 0 < d) :
    ramSel m d b = ∑ e ∈ d.divisors, if b*e ∣ m then (μ e : ℝ) else 0 := by
  unfold ramSel
  by_cases hm : b ∣ m
  · rw [← sum_filter]
    have he : d.divisors.filter (fun e => b*e ∣ m) = ((m/b).gcd d).divisors := by
      ext e
      have hg := Nat.gcd_pos_of_pos_right (m/b) hd
      simp only [mem_filter,Nat.mem_divisors,hd.ne',hg.ne',ne_eq,not_false_eq_true,
        and_true,← Nat.dvd_div_iff_mul_dvd hm,Nat.dvd_gcd_iff]
      exact and_comm
    rw [he,mobius_sum]
    simp only [hm,true_and,Nat.coprime_iff_gcd_eq_one]
  · rw [ite_eq_right (fun h => hm h.1)]
    symm
    exact sum_eq_zero fun e _ => ite_eq_right (fun h => hm (dvd_trans (dvd_mul_right b e) h))

lemma mean_mobius (d b : ℕ) (hd : 0 < d) (hb : 0 < b) :
    ramMean d b = ∑ e ∈ d.divisors, (μ e:ℝ) / ((b:ℝ)*e) := by
  have he : ∀ n : ℕ, 0 < n → ∑ e ∈ n.divisors, (e.totient:ℝ) = (n:ℝ) := by
    intro n _
    exact_mod_cast Nat.sum_totient n
  have hi := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := fun e : ℕ => (e.totient:ℝ))
    (g := fun n => (n:ℝ))).mp he d hd
  rw [Nat.sum_divisorsAntidiagonal (fun e k => (μ e:ℝ)*(k:ℝ))] at hi
  rw [ramMean,← hi,Finset.sum_div]
  refine sum_congr rfl fun e he => ?_
  rw [Nat.cast_div_charZero (Nat.mem_divisors.mp he).1]
  have he0 := Nat.pos_of_mem_divisors he
  field_simp

lemma multiple_sum (q K e : ℕ) (hK : q ≤ K) (he : 0 < e)
    (w : ℕ → ℝ) (hzero : ∀ n, q < n → w n = 0) :
    (∑ m ∈ Icc 1 q with e ∣ m, w m) = ∑ k ∈ Icc 1 K, w (e*k) := by
  rw [← sum_filter_of_ne (s := Icc 1 K) (f := fun k => w (e*k)) (p := fun k => e*k ≤ q)
    (fun k _ hw => le_of_not_gt fun ht => hw (hzero _ ht))]
  refine sum_nbij' (fun m => m/e) (fun k => e*k) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨ha,k,rfl⟩ := mem_filter.mp hm
    obtain ⟨hk,hq⟩ := mem_Icc.mp ha
    rw [Nat.mul_div_cancel_left k he]
    have hk0 : 1 ≤ k := Nat.pos_of_ne_zero fun hz => by simp [hz] at hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hk0,(Nat.le_mul_of_pos_left k he).trans (hq.trans hK)⟩,hq⟩
  · intro k hk
    obtain ⟨ha,hq⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos he (mem_Icc.mp ha).1,hq⟩,dvd_mul_right _ _⟩
  · exact fun _ hm => Nat.mul_div_cancel' (mem_filter.mp hm).2
  · exact fun k _ => Nat.mul_div_cancel_left k he
  · exact fun _ hm => congrArg w (Nat.mul_div_cancel' (mem_filter.mp hm).2).symm

lemma selector_weighted (q K d b : ℕ) (hK : q ≤ K) (hd : 0 < d) (hb : 0 < b)
    (w : ℕ → ℝ) (hzero : ∀ n, q < n → w n = 0) :
    (∑ m ∈ Icc 1 q, w m * ramSel m d b) =
      ∑ e ∈ d.divisors, (μ e:ℝ) * ∑ k ∈ Icc 1 K, w (b*e*k) := by
  simp_rw [selector_mobius _ d b hd,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [← Finset.mul_sum,← multiple_sum q K (b*e) hK (Nat.mul_pos hb (Nat.pos_of_mem_divisors he))
    w hzero,Finset.sum_filter, Finset.mul_sum]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> ring

end
end WangSieve.Ram

end SourceProjRamError
