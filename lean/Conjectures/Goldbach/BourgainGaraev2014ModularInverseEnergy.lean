import Mathlib
import Conjectures.Cuts.Taskaff37cc2582121318628cf4b

/- The inverse-sum fibres are grouped by integer levels after a simultaneous multiplier approximation. Each nonzero level product is counted with the divisor estimate from the registered QuarticEqualGapDivisors module. Reference: J. Bourgain and M. Z. Garaev, Sumsets of reciprocals in prime fields and multilinear Kloosterman sums, 2014. -/

namespace BG

theorem layer_card {p : ℕ} (hp : 0 < p) (S : Finset ℤ) (R : ℝ) (a : ℤ)
    (hR : 0 ≤ R) (hsize : ∀ w ∈ S, |(w:ℝ)| ≤ R)
    (hmod : ∀ w ∈ S, w ≡ a [ZMOD (p:ℤ)]) :
    (S.card:ℝ) ≤ 1 + 2*R/(p:ℝ) := by
  classical
  obtain hempty | hS := S.eq_empty_or_nonempty
  · simp [hempty]
    positivity
  let lo := S.min' hS
  let hi := S.max' hS
  have hlo : lo ∈ S := S.min'_mem hS
  have hhi : hi ∈ S := S.max'_mem hS
  let index := fun w : ℤ => ((w-lo)/(p:ℤ)).toNat
  have hpz : 0 < (p:ℤ) := by exact_mod_cast hp
  have reconstruct (w : ℤ) (hw : w ∈ S) : (index w : ℤ)*p+lo = w := by
    have hl : lo ≤ w := S.min'_le _ hw
    have hd : (p:ℤ) ∣ w-lo := Int.modEq_iff_dvd.mp ((hmod lo hlo).trans (hmod w hw).symm)
    dsimp [index]
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hpz.le), Int.ediv_mul_cancel hd]
    omega
  have hinj : (S : Set ℤ).InjOn index := by
    intro w hw z hz he
    have hw' := reconstruct w hw
    have hz' := reconstruct z hz
    rw [he] at hw'
    omega
  have hmap : Set.MapsTo index (S : Set ℤ) (Finset.range (index hi + 1)) := by
    intro w hw
    have hupper : w ≤ hi := S.le_max' _ hw
    have hm : (index w:ℤ)*p ≤ (index hi:ℤ)*p := by linarith [reconstruct w hw,reconstruct hi hhi]
    have hi' : (index w:ℤ) ≤ (index hi:ℤ) := le_of_mul_le_mul_right hm hpz
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (by exact_mod_cast hi')
  have hcard : S.card ≤ index hi+1 := by
    simpa using Finset.card_le_card_of_injOn index hmap hinj
  have hcard' : (S.card:ℝ) ≤ (index hi:ℝ)+1 := by exact_mod_cast hcard
  have hdiam : (index hi:ℝ)*(p:ℝ)+(lo:ℝ)=(hi:ℝ) := by exact_mod_cast reconstruct hi hhi
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hi' : (index hi:ℝ) ≤ 2*R/(p:ℝ) := (le_div_iff₀ hp').mpr (by
    linarith [(abs_le.mp (hsize lo hlo)).1,(abs_le.mp (hsize hi hhi)).2])
  linarith

end BG

open Finset
namespace BG

private def entry {p K : ℕ} (s : ℕ) (u : Fin K) : ZMod p := ((s+u.val : ℕ) : ZMod p)

def inverseSum {p K : ℕ} (s : ℕ) (xy : Fin K × Fin K) : ZMod p :=
  (entry s xy.1)⁻¹ + (entry s xy.2)⁻¹

def level {K : ℕ} (t b : ℤ) (xy : Fin K × Fin K) : ℤ :=
  t*(xy.1.val:ℤ)*xy.2.val + b*((xy.1.val:ℤ)+xy.2.val)

private def linearFactor {K : ℕ} (t b : ℤ) (u : Fin K) : ℤ := t*(u.val:ℤ)+b

private lemma linear_product {K : ℕ} (t b : ℤ) (xy : Fin K × Fin K) :
    linearFactor t b xy.1 * linearFactor t b xy.2 = t*level t b xy + b^2 := by
  unfold linearFactor level; ring

private lemma small_factor {K : ℕ} (t b : ℤ) (u : Fin K) :
    (linearFactor t b u).natAbs ≤ t.natAbs*K + b.natAbs := by
  calc
    _ ≤ (t*(u.val:ℤ)).natAbs + b.natAbs := Int.natAbs_add_le _ _
    _ ≤ _ := by rw [Int.natAbs_mul]; simpa only [Int.natAbs_natCast] using
        Nat.add_le_add_right (Nat.mul_le_mul_left t.natAbs u.isLt.le) b.natAbs

lemma level_size {K : ℕ} (t b : ℤ) (xy : Fin K × Fin K) :
    |(level t b xy : ℝ)| ≤ (t.natAbs : ℝ)*(K:ℝ)^2 + 2*(b.natAbs:ℝ)*K := by
  have hu : (xy.1.val:ℝ) ≤ K := by exact_mod_cast xy.1.isLt.le
  have hv : (xy.2.val:ℝ) ≤ K := by exact_mod_cast xy.2.isLt.le
  have ht : |(t:ℝ)| = (t.natAbs:ℝ) := by rw [Nat.cast_natAbs,Int.cast_abs]
  have hb : |(b:ℝ)| = (b.natAbs:ℝ) := by rw [Nat.cast_natAbs,Int.cast_abs]
  unfold level
  push_cast
  calc
    _ ≤ |(t:ℝ)*xy.1.val*xy.2.val| + |(b:ℝ)*(xy.1.val+xy.2.val)| := abs_add_le _ _
    _ = (t.natAbs:ℝ)*xy.1.val*xy.2.val + (b.natAbs:ℝ)*(xy.1.val+xy.2.val) := by
      simp only [abs_mul,ht,hb,abs_of_nonneg (by positivity : (0:ℝ)≤xy.1.val),
        abs_of_nonneg (by positivity : (0:ℝ)≤xy.2.val),abs_of_nonneg (by positivity : (0:ℝ)≤xy.1.val+xy.2.val)]
    _ ≤ (t.natAbs:ℝ)*K*K + (b.natAbs:ℝ)*(K+K) := by gcongr
    _ = _ := by ring

private lemma entry_ne {p K s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) (hsp : s + K ≤ p) (u : Fin K) :
    (entry s u : ZMod p) ≠ 0 := by
  change (((s + u.val : ℕ):ZMod p)) ≠ 0
  intro h
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp h
  have hle := Nat.le_of_dvd (show 0 < s+u.val by omega) hd
  have := u.isLt
  omega

private lemma product_residue {p K s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) (hsp : s + K ≤ p)
    (z : ZMod p) (hz : z ≠ 0) (t b : ℤ) (hb : (b:ZMod p)=(t:ZMod p)*((s:ZMod p)-z⁻¹))
    (xy : Fin K × Fin K) (hsum : inverseSum s xy=z) :
    ((t*level t b xy+b^2 : ℤ) : ZMod p) = (t:ZMod p)^2*(z⁻¹)^2 := by
  let x : ZMod p := entry s xy.1
  let y : ZMod p := entry s xy.2
  have hx : x ≠ 0 := entry_ne hs hsp _
  have hy : y ≠ 0 := entry_ne hs hsp _
  change x⁻¹+y⁻¹=z at hsum
  have hxy : x*y=z⁻¹*(x+y) := by
    field_simp [hx,hy] at hsum
    field_simp [hz]
    linear_combination -hsum
  have hprod : (x-z⁻¹)*(y-z⁻¹)=(z⁻¹)^2 := by linear_combination hxy
  have hf (u : Fin K) : ((linearFactor t b u : ℤ):ZMod p)=(t:ZMod p)*(entry s u - z⁻¹) := by
    simp only [linearFactor,entry,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_add,hb]
    ring
  rw [← linear_product t b xy,Int.cast_mul,hf,hf]
  change (t:ZMod p)*(x-z⁻¹)*((t:ZMod p)*(y-z⁻¹)) = _
  calc
    _ = (t:ZMod p)^2*((x-z⁻¹)*(y-z⁻¹)) := by ring
    _ = _ := by rw [hprod]

private lemma inject_factor {K : ℕ} {t b : ℤ} (ht : 0<t) {u v : Fin K}
    (h : linearFactor t b u = linearFactor t b v) : u=v := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  apply mul_left_cancel₀ ht.ne' (b := (u.val:ℤ)) (c := (v.val:ℤ))
  exact add_right_cancel h

/-- For one integer level, the first signed factor determines the pair and is a
signed divisor of the fixed, nonzero product. -/
private lemma fixed_count {K : ℕ} (t b w : ℤ) (ht : 0<t) (hR : t*w+b^2≠0)
    (A : Finset (Fin K × Fin K)) :
    (A.filter (fun xy => level t b xy=w)).card ≤ (t*w+b^2).divisors.card := by
  classical
  apply Finset.card_le_card_of_injOn (fun xy => linearFactor t b xy.1)
  · intro xy hxy
    have hw := (mem_filter.mp hxy).2
    have hprod := linear_product t b xy
    rw [hw] at hprod
    exact Int.mem_divisors.mpr ⟨⟨linearFactor t b xy.2,hprod.symm⟩,hR⟩
  · intro xy hxy uv huv hone
    change linearFactor t b xy.1 = linearFactor t b uv.1 at hone
    have hxy' := linear_product t b xy
    have huv' := linear_product t b uv
    rw [(mem_filter.mp hxy).2] at hxy'
    rw [(mem_filter.mp huv).2] at huv'
    have hne : linearFactor t b xy.1 ≠ 0 := fun h => hR (by simpa [h] using hxy'.symm)
    have htwo : linearFactor t b xy.2 = linearFactor t b uv.2 := by
      apply mul_left_cancel₀ hne
      rw [hxy', hone, huv']
    exact Prod.ext (inject_factor ht hone) (inject_factor ht htwo)

/-- An inverse-sum fibre at a nonzero residue is covered by short integer levels.
On each level, an ordered pair is determined by one signed divisor. -/
theorem nonzero_fiber_card_le {p K s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) (hsp : s+K ≤ p)
    (z : ZMod p) (hz : z ≠ 0) (t b : ℤ) (ht : 0 < t) (htp : t < (p:ℤ))
    (hb : (b:ZMod p)=(t:ZMod p)*((s:ZMod p)-z⁻¹)) (R D : ℝ)
    (hR : (t.natAbs:ℝ)*(K:ℝ)^2 + 2*(b.natAbs:ℝ)*K ≤ R) (hD : 0 ≤ D)
    (hdiv : ∀ w : ℤ, w ≠ 0 → w.natAbs ≤ (t.natAbs*K+b.natAbs)^2 → (w.divisors.card:ℝ) ≤ D) :
    (((univ : Finset (Fin K × Fin K)).filter (fun xy =>
      ((s+xy.1.val:ℕ):ZMod p)⁻¹ + ((s+xy.2.val:ℕ):ZMod p)⁻¹ = z)).card:ℝ) ≤
        (1+2*R/(p:ℝ))*D := by
  classical
  let A := (univ : Finset (Fin K × Fin K)).filter (fun xy => inverseSum s xy = z)
  let S := A.image (level t b)
  change (A.card:ℝ) ≤ _
  have htZ : (t:ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd t p).mp h
    exact (not_le_of_gt htp) (Int.le_of_dvd ht hd)
  have hconstant : (t:ZMod p)^2*(z⁻¹)^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ htZ) (pow_ne_zero _ (inv_ne_zero hz))
  let c : ZMod p := (t:ZMod p)⁻¹*((t:ZMod p)^2*(z⁻¹)^2-(b:ZMod p)^2)
  have residue (w : ℤ) (hw : w ∈ S) : w ≡ (c.val:ℤ) [ZMOD (p:ℤ)] := by
    obtain ⟨xy,hxy,rfl⟩ := mem_image.mp hw
    have hprod := product_residue hs hsp z hz t b hb xy (mem_filter.mp hxy).2
    push_cast at hprod
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
    dsimp [c]
    apply (eq_inv_mul_iff_mul_eq₀ htZ).2
    linear_combination hprod
  have hsize (w : ℤ) (hw : w ∈ S) : |(w:ℝ)| ≤ R := by
    obtain ⟨xy,_,rfl⟩ := mem_image.mp hw
    exact (level_size t b xy).trans hR
  have hR0 : 0 ≤ R := (by positivity : (0:ℝ) ≤ (t.natAbs:ℝ)*(K:ℝ)^2 + 2*(b.natAbs:ℝ)*K).trans hR
  have hlevels := layer_card (Fact.out : p.Prime).pos S R (c.val:ℤ) hR0 hsize residue
  have hcell (w : ℤ) (hw : w ∈ S) :
      ((A.filter (fun xy => level t b xy=w)).card:ℝ) ≤ D := by
    obtain ⟨xy,hxy,he⟩ := mem_image.mp hw
    have hprod := product_residue hs hsp z hz t b hb xy (mem_filter.mp hxy).2
    rw [he] at hprod
    have hne : t*w+b^2 ≠ 0 := by
      intro hz'
      rw [hz', Int.cast_zero] at hprod
      exact hconstant hprod.symm
    have hpairs := linear_product t b xy
    rw [he] at hpairs
    have hfac : (t*w+b^2).natAbs ≤ (t.natAbs*K+b.natAbs)^2 := by
      rw [← hpairs, Int.natAbs_mul, pow_two]
      exact Nat.mul_le_mul (small_factor t b xy.1) (small_factor t b xy.2)
    have hc := fixed_count t b w ht hne A
    exact (show ((A.filter (fun xy => level t b xy=w)).card:ℝ) ≤ (t*w+b^2).divisors.card by exact_mod_cast hc).trans
      (hdiv _ hne hfac)
  have hpartition : A.card = ∑ w ∈ S, (A.filter (fun xy => level t b xy=w)).card :=
    card_eq_sum_card_fiberwise fun _ h => mem_image_of_mem _ h
  calc
    _ = ∑ w ∈ S, ((A.filter (fun xy => level t b xy=w)).card:ℝ) := by exact_mod_cast hpartition
    _ ≤ ∑ _ ∈ S, D := sum_le_sum hcell
    _ = (S.card:ℝ)*D := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hlevels hD

end BG

namespace BG

theorem smallMultiplier {p K : ℕ} (hp : 3 ≤ p) (hK : 1 ≤ K) (hKp : K ≤ p) (c : ZMod p) :
    ∃ t b : ℤ, 0 < t ∧ t < (p : ℤ) ∧ (b : ZMod p) = (t : ZMod p) * c ∧
      (t : ℝ) ≤ Real.sqrt ((p : ℝ) / K) ∧ |(b : ℝ)| ≤ Real.sqrt ((p : ℝ) * K) := by
  let _ : NeZero p := ⟨by omega⟩
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hk : (0 : ℝ) < K := by linarith
  have hpr0 : (0 : ℝ) < p := by linarith
  have hkp : (K : ℝ) ≤ p := by exact_mod_cast hKp
  let R := Real.sqrt ((p : ℝ) / K)
  let M : ℕ := ⌊R⌋₊
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr ((le_div_iff₀ hk).mpr (by linarith))
  have hM : 0 < M := (Nat.one_le_floor_iff R).mpr hR
  obtain ⟨j, t, ht, htm, err⟩ := Real.exists_int_int_abs_mul_sub_le ((c.val : ℝ) / p) hM
  let b : ℤ := t * c.val - j * p
  have htR : (t : ℝ) ≤ R := (show (t : ℝ) ≤ M by exact_mod_cast htm).trans (Nat.floor_le (by linarith))
  have hRlt : R < (p : ℝ) := by
    apply (Real.sqrt_lt (by positivity) hpr0.le).mpr
    have ha : (p : ℝ)/K ≤ p := div_le_self hpr0.le hk1
    nlinarith
  refine ⟨t,b,ht,by exact_mod_cast htR.trans_lt hRlt, ?_, htR, ?_⟩
  · simp [b]
  have heq : (b : ℝ) = ((t : ℝ) * ((c.val : ℝ) / p) - (j : ℝ)) * p := by
    dsimp [b]; push_cast; field_simp
  rw [heq, abs_mul, abs_of_pos hpr0]
  calc
    _ ≤ (1 / ((M : ℝ)+1)) * p := mul_le_mul_of_nonneg_right err hpr0.le
    _ = (p : ℝ) / (M+1) := by ring
    _ ≤ (p : ℝ) / R := div_le_div_of_nonneg_left hpr0.le (by linarith) (Nat.lt_floor_add_one R).le
    _ = Real.sqrt ((p : ℝ) * K) := by
      rw [Real.sqrt_mul hpr0.le, div_eq_iff (by linarith : R ≠ 0)]
      dsimp [R]
      rw [Real.sqrt_div hpr0.le]
      field_simp [(Real.sqrt_pos.2 hk).ne']
      nlinarith [Real.sq_sqrt hpr0.le,
        congrArg (fun z : ℝ => z * Real.sqrt (K : ℝ)) (Real.sq_sqrt hpr0.le)]

end BG

namespace BG

theorem radius_le {p K : ℕ} (hp : 0 < p) (hK : 0 < K) {t b : ℤ} (ht : 0 < t)
    (htr : (t : ℝ) ≤ Real.sqrt ((p : ℝ) / K)) (hbr : |(b : ℝ)| ≤ Real.sqrt ((p : ℝ) * K)) :
    (t.natAbs : ℝ) * (K : ℝ)^2 + 2 * (b.natAbs : ℝ) * K ≤
      3 * (K : ℝ) * Real.sqrt ((p : ℝ) * K) := by
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have he : Real.sqrt ((p : ℝ) / K) * K = Real.sqrt ((p : ℝ) * K) := by
    rw [Real.sqrt_div hp0, Real.sqrt_mul hp0]
    field_simp [(Real.sqrt_pos.2 hk).ne']
    nlinarith [Real.sq_sqrt hk.le, congrArg (fun z : ℝ => Real.sqrt (p : ℝ) * z) (Real.sq_sqrt hk.le)]
  simp only [Nat.cast_natAbs, Int.cast_abs, abs_of_pos ht0]
  calc
    _ ≤ Real.sqrt ((p : ℝ) / K) * (K : ℝ)^2 + 2 * Real.sqrt ((p : ℝ) * K) * K := by gcongr
    _ = 3 * (K : ℝ) * Real.sqrt ((p : ℝ) * K) := by rw [sq, ← mul_assoc, he]; ring

theorem divisor_budget {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (p K : ℕ) (t b : ℤ), 3 ≤ p → K ≤ p → 0 < t → t < (p : ℤ) →
      |(b : ℝ)| ≤ Real.sqrt ((p : ℝ) * K) → ∀ w : ℤ, w ≠ 0 →
      w.natAbs ≤ (t.natAbs * K + b.natAbs)^2 → (w.divisors.card : ℝ) ≤ A * (p : ℝ)^ε := by
  obtain ⟨C,hC,hτ⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow (show 0 < ε/6 by linarith)
  refine ⟨2*C, by positivity, ?_⟩
  intro p K t b hp hK ht htp hbr w hw hwsize
  have hKp : (K : ℝ) ≤ p := by exact_mod_cast hK
  have hbp : b.natAbs ≤ p := by
    have hs : Real.sqrt ((p : ℝ)*K) ≤ (p : ℝ) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by rw [sq]; gcongr⟩
    have hb' : (b.natAbs : ℝ) ≤ p := by simpa only [Nat.cast_natAbs, Int.cast_abs] using hbr.trans hs
    exact_mod_cast hb'
  have htn : t.natAbs ≤ p := by
    have := htp.le
    rwa [← abs_of_nonneg ht.le, ← Int.natCast_natAbs, Int.ofNat_le] at this
  have hpow : t.natAbs * K + b.natAbs ≤ p^3 := by
    calc
      _ ≤ p*p+p := Nat.add_le_add (Nat.mul_le_mul htn hK) hbp
      _ ≤ p^3 := by nlinarith [Nat.mul_le_mul_left (p*p) (show 2 ≤ p by omega), Nat.le_mul_self p]
  have hz : w.natAbs ≤ p^6 := by
    calc
      _ ≤ (t.natAbs * K + b.natAbs)^2 := hwsize
      _ ≤ (p^3)^2 := by gcongr
      _ = p^6 := by ring
  have hr : (w.natAbs : ℝ) ≤ (p : ℝ)^6 := by exact_mod_cast hz
  have hτw := hτ w.natAbs (Int.natAbs_ne_zero.mpr hw)
  rw [QuarticEqualGapDivisors.int_card]; push_cast
  calc
    _ ≤ 2 * (C * (w.natAbs : ℝ)^(ε/6)) := by gcongr
    _ ≤ 2 * (C * (((p : ℝ)^6 : ℝ)^(ε/6))) := by gcongr
    _ = (2*C)*(p : ℝ)^ε := by
      rw [← Real.rpow_natCast (p : ℝ) 6, ← Real.rpow_mul (by positivity)]
      norm_num
      ring_nf

end BG

open Finset
namespace BG

private def fourToPairs (A : Type*) : (Fin 4 → A) ≃ (A × A) × (A × A) where
  toFun f := ((f 0, f 1), (f 2, f 3))
  invFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl

/-- The zero-sum fibre has at most one second coordinate for each first coordinate. -/
private theorem zero_fibre {K : ℕ} {G : Type*} [AddGroup G] [DecidableEq G]
    (z : Fin K → G) (hz : Function.Injective z) :
    ((univ : Finset (Fin K × Fin K)).filter (fun u => z u.1 + z u.2 = 0)).card ≤ K := by
  classical
  calc
    _ ≤ (univ : Finset (Fin K)).card := by
      apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
      intro a ha b hb hab
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      apply Prod.ext hab
      apply hz
      apply add_left_cancel (a := z a.1)
      rw [ha', hab, hb']
    _ = K := by simp

/-- Count two ordered pairs with equal sum; nonzero and zero sums are estimated separately. -/
theorem energy_le {K : ℕ} {G : Type*} [AddGroup G] [DecidableEq G]
    (z : Fin K → G) (hz : Function.Injective z) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ ell : G, ell ≠ 0 →
      (((univ : Finset (Fin K × Fin K)).filter (fun xy => z xy.1 + z xy.2 = ell)).card : ℝ) ≤ D) :
    (((univ : Finset (Fin 4 → Fin K)).filter
      (fun f => z (f 0) + z (f 1) = z (f 2) + z (f 3))).card : ℝ) ≤
      (D + 1) * (K : ℝ)^2 := by
  classical
  let F (ell : G) := (univ : Finset (Fin K × Fin K)).filter (fun xy => z xy.1 + z xy.2 = ell)
  let v (x : Fin K × Fin K) := z x.1 + z x.2
  let pairs := (univ : Finset ((Fin K × Fin K) × (Fin K × Fin K))).filter
    (fun xy => v xy.2 = v xy.1)
  have hc : ((univ : Finset (Fin 4 → Fin K)).filter
      (fun f => z (f 0) + z (f 1) = z (f 2) + z (f 3))).card = pairs.card := by
    apply card_equiv (fourToPairs (Fin K))
    intro f
    simp only [mem_filter,mem_univ,true_and,pairs,fourToPairs,Equiv.coe_fn_mk,v]
    exact eq_comm
  have hpairs : pairs.card = ∑ a : Fin K × Fin K, (F (v a)).card := by
    simp only [pairs, card_filter, Fintype.sum_prod_type (f := fun w : (Fin K × Fin K) × (Fin K × Fin K) => if v w.2 = v w.1 then 1 else 0), F, v]
  have hzero : ((F 0).card : ℝ) ≤ K := by exact_mod_cast zero_fibre z hz
  have hpoint (u : Fin K × Fin K) : ((F (v u)).card : ℝ) ≤ D + (if v u = 0 then (K:ℝ) else 0) := by
    by_cases hv : v u = 0
    · rw [hv, ite_eq_left rfl]
      linarith only [hzero,hD]
    · rw [ite_eq_right hv, add_zero]; exact h (v u) hv
  rw [hc,hpairs,Nat.cast_sum]
  calc
    (∑ u : Fin K × Fin K, ((F (v u)).card : ℝ)) ≤ ∑ u : Fin K × Fin K,
        (D + (if v u = 0 then (K:ℝ) else 0)) := sum_le_sum fun u _ => hpoint u
    _ = (K:ℝ)^2 * D + ((F 0).card:ℝ) * K := by
      rw [sum_add_distrib, ← sum_filter]
      simp [F,v,pow_two]
    _ ≤ (D+1)*(K:ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_right hzero (Nat.cast_nonneg K)]

/-- Apply the energy estimate to the least-residue inverses used in the frozen statement. -/
theorem inverse_energy_le {p s K : ℕ} [Fact p.Prime] (hs : s + K ≤ p) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ ell : ZMod p, ell ≠ 0 →
      (((univ : Finset (Fin K × Fin K)).filter (fun xy =>
        (((s+xy.1.val : ℕ):ZMod p))⁻¹ + (((s+xy.2.val : ℕ):ZMod p))⁻¹ = ell)).card : ℝ) ≤ D) :
    (((univ : Finset (Fin 4 → Fin K)).filter (fun f =>
      (ZMod.val ((((s+(f 0).val : ℕ):ZMod p))⁻¹) + ZMod.val ((((s+(f 1).val : ℕ):ZMod p))⁻¹)) % p =
      (ZMod.val ((((s+(f 2).val : ℕ):ZMod p))⁻¹) + ZMod.val ((((s+(f 3).val : ℕ):ZMod p))⁻¹)) % p)).card : ℝ) ≤
      (D+1)*(K:ℝ)^2 := by
  classical
  let z := fun i : Fin K => (((s+i.val : ℕ):ZMod p))⁻¹
  have hzi : Function.Injective z := by
    intro i j hij
    apply Fin.ext
    have hcast : (((s+i.val : ℕ):ZMod p)) = ((s+j.val : ℕ):ZMod p) := inv_injective hij
    have hm := (ZMod.natCast_eq_natCast_iff' (s+i.val) (s+j.val) p).mp hcast
    rw [Nat.mod_eq_of_lt (by omega : s+i.val < p), Nat.mod_eq_of_lt (by omega : s+j.val < p)] at hm
    omega
  have he := energy_le z hzi hD h
  convert! he using 3
  ext f
  simp only [mem_filter, mem_univ, true_and, z]
  rw [← ZMod.natCast_eq_natCast_iff']
  simp

end BG

namespace BG

theorem final_bound {p K : ℕ} (hp : 3 ≤ p) (hK : 1 ≤ K)
    {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ((1+2*(3*(K:ℝ)*Real.sqrt ((p:ℝ)*K))/(p:ℝ))*(A*(p:ℝ)^ε)+1)*(K:ℝ)^2 ≤
      (6*A+1)*(p:ℝ)^ε*((K:ℝ)^((7:ℝ)/2)*(p:ℝ)^(-((1:ℝ)/2))+(K:ℝ)^2) := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp0 : (0:ℝ) < p := by linarith
  have hK0 : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hpε : 1 ≤ (p:ℝ)^ε := Real.one_le_rpow hp1 hε.le
  have hpε₀ : 0 ≤ (p:ℝ)^ε := by positivity
  have hdim : (K:ℝ)^((7:ℝ)/2) = (K:ℝ)^3*Real.sqrt (K:ℝ) := by
    rw [show (7:ℝ)/2 = (3:ℝ) + (1:ℝ)/2 by norm_num, Real.rpow_add hK0,
      ← Real.sqrt_eq_rpow]
    norm_num
  have hden : (p:ℝ)^(-((1:ℝ)/2)) = (Real.sqrt (p:ℝ))⁻¹ := by
    rw [Real.rpow_neg hp0.le, ← Real.sqrt_eq_rpow]
  have hratio : Real.sqrt (p:ℝ)/(p:ℝ) = (Real.sqrt (p:ℝ))⁻¹ := by
    apply (div_eq_iff hp0.ne').mpr
    calc Real.sqrt (p:ℝ) = (Real.sqrt (p:ℝ))⁻¹*(Real.sqrt (p:ℝ))^2 := by
          field_simp [(Real.sqrt_pos.mpr hp0).ne']
        _ = _ := by rw [Real.sq_sqrt hp0.le]
  have hscale : (K:ℝ)*Real.sqrt ((p:ℝ)*K)*(K:ℝ)^2/(p:ℝ) =
      (K:ℝ)^((7:ℝ)/2)*(p:ℝ)^(-((1:ℝ)/2)) := by
    rw [Real.sqrt_mul hp0.le, hdim, hden]
    calc _ = ((K:ℝ)^3*Real.sqrt (K:ℝ))*(Real.sqrt (p:ℝ)/p) := by ring
         _ = _ := by rw [hratio]
  have hpower : 0 ≤ (K:ℝ)^((7:ℝ)/2)*(p:ℝ)^(-((1:ℝ)/2)) := by positivity
  have hmain : 6*A*(p:ℝ)^ε ≤ (6*A+1)*(p:ℝ)^ε := by linarith
  have herr : A*(p:ℝ)^ε+1 ≤ (6*A+1)*(p:ℝ)^ε := by
    nlinarith [mul_nonneg hA.le hpε₀]
  calc
    _ = 6*A*(p:ℝ)^ε*((K:ℝ)^((7:ℝ)/2)*(p:ℝ)^(-((1:ℝ)/2)))+
          (A*(p:ℝ)^ε+1)*(K:ℝ)^2 := by rw [← hscale]; ring
    _ ≤ (6*A+1)*(p:ℝ)^ε*((K:ℝ)^((7:ℝ)/2)*(p:ℝ)^(-((1:ℝ)/2)))+
          (6*A+1)*(p:ℝ)^ε*(K:ℝ)^2 := by
      exact add_le_add (mul_le_mul_of_nonneg_right hmain hpower)
        (mul_le_mul_of_nonneg_right herr (sq_nonneg _))
    _ = _ := by ring

end BG

theorem Conjectures.Goldbach.BourgainGaraev2014ModularInverseEnergy : letI := Classical.propDecidable;
∀ ε : ℝ, 0 < ε →
  ∃ C_bg : ℝ, 0 < C_bg ∧
    ∀ (p K₀ K : ℕ),
      3 ≤ p → p.Prime → 1 ≤ K → K₀ + K ≤ p - 1 →
      (let J : Finset ℕ := Finset.Icc (K₀ + 1) (K₀ + K);
       let invMod : ℕ → ℕ := fun k => ZMod.val ((k : ZMod p)⁻¹);
       ((((Finset.univ : Finset (Fin 4 → Fin K)).filter
           (fun f : Fin 4 → Fin K =>
             (invMod (K₀ + 1 + (f 0).val) + invMod (K₀ + 1 + (f 1).val)) % p =
             (invMod (K₀ + 1 + (f 2).val) + invMod (K₀ + 1 + (f 3).val)) % p)).card : ℝ)) ≤
         C_bg * ((p : ℝ) ^ ε) *
           (((K : ℝ) ^ ((7 : ℝ) / 2)) * ((p : ℝ) ^ (-((1 : ℝ) / 2))) +
            ((K : ℝ) ^ 2)) *
           (((J.card : ℝ) / (K : ℝ)))) := by
  classical
  intro ε hε
  obtain ⟨A,hA,div_bound⟩ := BG.divisor_budget hε
  refine ⟨6*A+1,by positivity,?_⟩
  intro p K₀ K hp hprime hK hK₀
  let _ : Fact p.Prime := ⟨hprime⟩
  let s := K₀+1
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hsp : s+K ≤ p := by dsimp [s]; omega
  have hKp : K ≤ p := by omega
  let R := 3*(K:ℝ)*Real.sqrt ((p:ℝ)*K)
  let D := A*(p:ℝ)^ε
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hbound : 0 ≤ (1+2*R/(p:ℝ))*D := by positivity
  have henergy := BG.inverse_energy_le (s:=s) (K:=K) (p:=p) hsp hbound (fun z hz => by
    obtain ⟨t,b,ht,htp,hb,htr,hbr⟩ := BG.smallMultiplier hp hK hKp ((s:ZMod p)-z⁻¹)
    exact BG.nonzero_fiber_card_le hs hsp z hz t b ht htp hb R D
      (BG.radius_le (by omega) (by omega) ht htr hbr) hD (div_bound p K t b hp hKp ht htp hbr))
  have hj : (Finset.Icc (K₀+1) (K₀+K)).card = K := by rw [Nat.card_Icc]; omega
  dsimp only
  rw [hj, div_self (by positivity : (K:ℝ) ≠ 0), mul_one]
  convert! henergy.trans (BG.final_bound hp hK hε hA) using 3
  ext f
  simp [s]
