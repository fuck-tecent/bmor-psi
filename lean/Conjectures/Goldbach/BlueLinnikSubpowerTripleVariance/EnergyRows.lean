import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.EnergyFinal

/- SplitGeoDefs -/
section

/-! A residue bound for one ordered pair in the first cusp.
The geometric definitions and seed conventions are from the Fouvry-Iwaniec
average theorem in the Goldbach library. -/

noncomputable section
namespace GBLin.SplitGeo
open Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom Finset
open scoped ComplexConjugate

def slot (a : ℤ) (H j l : ℕ) (w : ℕ → ℕ → ℂ) (d : ℕ) (i : ℤ) : ℂ :=
  ∑ k ∈ Icc 1 H, ∑ h ∈ Icc 1 H,
    w k h * expo ((a : ℝ) * ((k : ℝ) * d + (h : ℝ) * i) / (j * (l : ℝ)))

def complete (a : ℤ) (H j l l' : ℕ) (w w' : ℕ → ℕ → ℂ) : ℂ :=
  ∑ d ∈ units (j*l*l'),
    slot a H j l w d (d.gcdA (j*l*l')) * conj (slot a H j l' w' d (d.gcdA (j*l*l')))

def Majorizes (a : ℤ) (H : ℕ) (R : ℕ → ℕ → ℕ → ℝ) : Prop :=
  (∀ j l l', 0 ≤ R j l l') ∧
  ∀ {b : ℤ}, b.natAbs = a.natAbs → ∀ {j l l' : ℕ}, 0 < j → 0 < l → 0 < l' →
    ∀ w w' : ℕ → ℕ → ℂ, (∀ k h, ‖w k h‖ ≤ 1) → (∀ k h, ‖w' k h‖ ≤ 1) →
      ‖complete b H j l l' w w'‖ ≤ R j l l'

def arithmeticBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ {X U H : ℕ} {B : ℝ} {a : ℤ},
    3 ≤ X → U ≤ X → 1 ≤ H → H^2 ≤ U → 1 ≤ B → B * H ≤ U →
    a ≠ 0 → a.natAbs ≤ X →
    ∃ R : ℕ → ℕ → ℕ → ℝ, Majorizes a H R ∧
      (∑ p ∈ Collisions.denoms U, ∑ j ∈ Icc 1 ⌊200000*B⌋₊, R j p.1 p.2 / j)
        ≤ C * (X : ℝ)^ε * (U : ℝ)^4 * (H : ℝ)^2

def pairTrig (a : ℤ) (H l l' : ℕ) (α : ℕ → ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ Icc 1 H, ∑ h ∈ Icc 1 H,
    α k l * conj (α h l') * expo (-(freq a (k,l) (h,l') : ℝ) * x)

end GBLin.SplitGeo

end

end

/- SplitGeoCRT -/
section

/-!
The common residue of two angular sums. We use a zero extension at non-units,
so that both the reduction in modulus and the Chinese remainder argument can
be carried out on ordinary intervals, including when a modulus equals one.
-/

noncomputable section
namespace GBLin.SplitGeo
open Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom Finset
open scoped ComplexConjugate

theorem sum_rect {V : Type} [AddCommMonoid V] (m n : ℕ) (f : ℕ → V) :
    (∑ d ∈ range (m * n), f d) =
      ∑ x ∈ range m, ∑ t ∈ range n, f (x + m * t) := by
  rw [sum_comm]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    exact congrArg _ (sum_congr rfl fun x _ => by rw [Nat.add_comm])

theorem sum_nat_mod {V : Type} [AddCommMonoid V] (n : ℕ) [NeZero n]
    (f : ZMod n → V) : (∑ x ∈ range n, f x) = ∑ x : ZMod n, f x := by
  refine sum_bij (fun i _ => (i : ZMod n)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj hij
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp hij).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  · exact fun t _ => ⟨t.val, mem_range.mpr t.val_lt, ZMod.natCast_zmod_val t⟩

private theorem sum_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hc : m.Coprime n) (f g : ℕ → ℂ) :
    (∑ d ∈ range (m * n), f (d % m) * g (d % n)) =
      (∑ x ∈ range m, f x) * ∑ y ∈ range n, g y := by
  rw [sum_mul_sum, ← sum_product']
  refine sum_bij (fun d _ => (d % m, d % n)) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun d _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),
      mem_range.mpr (Nat.mod_lt _ hn)⟩
  · intro i hi j hj hij
    have h := (Nat.modEq_and_modEq_iff_modEq_mul (a := i) (b := j) hc).mp
      ⟨(Prod.mk.inj hij).1, (Prod.mk.inj hij).2⟩
    exact h.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    obtain ⟨t, ht, ht'⟩ := Nat.chineseRemainder hc x y
    refine ⟨t % (m*n), mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hm hn)), ?_⟩
    rw [Nat.mod_mod_of_dvd t (dvd_mul_right m n), Nat.mod_mod_of_dvd t (dvd_mul_left n m)]
    exact Prod.ext (Eq.trans ht (Nat.mod_eq_of_lt (mem_range.mp hx)))
      (Eq.trans ht' (Nat.mod_eq_of_lt (mem_range.mp hy)))

def cell (a : ℤ) (H : ℕ) (w : ℕ → ℕ → ℂ) (q d : ℕ) : ℂ :=
  if hq : q = 0 then 0 else
    let _ : NeZero q := ⟨hq⟩
    if d.Coprime q then
      ∑ k ∈ Icc 1 H, ∑ h ∈ Icc 1 H, w k h * phase
        ((a : ZMod q) * ((k : ZMod q) * (d : ZMod q) + (h : ZMod q) * (d : ZMod q)⁻¹))
    else 0

theorem cell_congr (a : ℤ) (H : ℕ) (w : ℕ → ℕ → ℂ) {q d e : ℕ}
    (h : d ≡ e [MOD q]) : cell a H w q d = cell a H w q e := by
  simp only [cell, Nat.Coprime, h.gcd_eq, (ZMod.natCast_eq_natCast_iff _ _ _).mpr h]

theorem cell_zero (a : ℤ) (H : ℕ) (w : ℕ → ℕ → ℂ) {q d : ℕ}
    (h : ¬ d.Coprime q) : cell a H w q d = 0 := by simp [cell, h]

theorem inv_from_ab {m q d : ℕ} (hd : d.Coprime m) (hq : q ∣ m) :
    (d : ZMod q)⁻¹ = (d.gcdA m : ZMod q) := by
  have he := congrArg (fun x : ℤ => (x : ZMod q)) (Nat.gcd_eq_gcd_ab d m)
  rw [show d.gcd m = 1 from hd] at he
  push_cast at he
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hq, zero_mul, add_zero] at he
  have hd' := hd.of_dvd_right hq
  apply ((ZMod.isUnit_iff_coprime _ _).mpr hd').mul_right_inj.mp
  exact (ZMod.coe_mul_inv_eq_one _ hd').trans he

theorem cell_eq_slot (a : ℤ) (H : ℕ) (w : ℕ → ℕ → ℂ) {j l m d : ℕ}
    (hjl : 0 < j*l) (hd : d.Coprime m) (hq : j*l ∣ m) :
    cell a H w (j*l) d = slot a H j l w d (d.gcdA m) := by
  let _ : NeZero (j*l) := ⟨hjl.ne'⟩
  simp only [cell, hjl.ne', ↓reduceDIte, slot]
  rw [ite_eq_left (hd.of_dvd_right hq)]
  refine sum_congr rfl fun k _ => sum_congr rfl fun h _ => congrArg (w k h * ·) ?_
  have hz : (a : ZMod (j*l)) * ((k : ZMod (j*l)) * d + (h : ZMod (j*l)) *
      (d : ZMod (j*l))⁻¹) = ((a * ((k:ℤ)*d + h*d.gcdA m) : ℤ) : ZMod (j*l)) := by
    rw [inv_from_ab hd hq]
    push_cast
    rfl
  rw [phase, hz, ZMod.stdAddChar_coe, expo]
  push_cast
  congr 1
  ring

theorem complete_cells (a : ℤ) (H : ℕ) {j l l' : ℕ}
    (hj : 0 < j) (hl : 0 < l) (hl' : 0 < l') (w w' : ℕ → ℕ → ℂ) :
    complete a H j l l' w w' =
      ∑ d ∈ range (j*l*l'), cell a H w (j*l) d * conj (cell a H w' (j*l') d) := by
  rw [complete, units, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  split_ifs with hd
  · rw [cell_eq_slot a H w (Nat.mul_pos hj hl) hd (dvd_mul_right _ _),
      cell_eq_slot a H w' (Nat.mul_pos hj hl') hd (by rw [mul_right_comm]; exact dvd_mul_right _ _)]
  · by_cases h : d.Coprime (j*l)
    · have h' : ¬ d.Coprime (j*l') :=
        fun h' => hd <| h.mul_right ((Nat.coprime_mul_iff_right.mp h').2)
      rw [cell_zero a H w' h', map_zero, mul_zero]
    · rw [cell_zero a H w h, zero_mul]

def liftSum (a : ℤ) (H M u : ℕ) (w : ℕ → ℕ → ℂ) (x : ℕ) : ℂ :=
  ∑ t ∈ range u, cell a H w (M*u) (x + M*t)

theorem cells_split (a : ℤ) (H M g : ℕ) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (huv : u.Coprime v) (w w' : ℕ → ℕ → ℂ) :
    (∑ d ∈ range (M*(u*v)*g), cell a H w (M*u) d * conj (cell a H w' (M*v) d)) =
      (g:ℂ) * ∑ x ∈ range M, liftSum a H M u w x * conj (liftSum a H M v w' x) := by
  rw [sum_rect]
  have hl (d k : ℕ) : d + M*(u*v)*k ≡ d [MOD M*(u*v)] := Nat.add_mul_mod_self_left _ _ _
  have h₁ (d k : ℕ) : cell a H w (M*u) (d + M*(u*v)*k) = cell a H w (M*u) d :=
    cell_congr a H w ((hl d k).of_dvd (mul_dvd_mul_left M (dvd_mul_right u v)))
  have h₂ (d k : ℕ) : cell a H w' (M*v) (d + M*(u*v)*k) = cell a H w' (M*v) d :=
    cell_congr a H w' ((hl d k).of_dvd (mul_dvd_mul_left M (dvd_mul_left v u)))
  simp only [h₁, h₂, sum_const, card_range, nsmul_eq_mul]
  rw [← mul_sum, sum_rect]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [liftSum, liftSum, map_sum]
  rw [← sum_coprime hu hv huv (fun t => cell a H w (M*u) (x + M*t))
    (fun t => conj (cell a H w' (M*v) (x + M*t)))]
  refine sum_congr rfl fun t _ => ?_
  have hh (n : ℕ) : x + M*(t % n) ≡ x + M*t [MOD M*n] := by
    apply Nat.ModEq.add_left
    show M * (t % n) % (M*n) = M*t % (M*n)
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  rw [cell_congr a H w (hh u), cell_congr a H w' (hh v)]

theorem complete_eq_lift (a : ℤ) (H : ℕ) {j l l' : ℕ}
    (hj : 0 < j) (hl : 0 < l) (hl' : 0 < l') (w w' : ℕ → ℕ → ℂ) :
    let g := l.gcd l'
    let M := j*g
    complete a H j l l' w w' =
      (g:ℂ) * ∑ x ∈ range M, liftSum a H M (l/g) w x * conj (liftSum a H M (l'/g) w' x) := by
  let g := l.gcd l'
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hl
  have he : g * (l/g) = l := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hf : g * (l'/g) = l' := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hu : 0 < l/g := Nat.div_pos (Nat.le_of_dvd hl (Nat.gcd_dvd_left _ _)) hg
  have hv : 0 < l'/g := Nat.div_pos (Nat.le_of_dvd hl' (Nat.gcd_dvd_right _ _)) hg
  have eh := cells_split a H (j*g) g hu hv (Nat.coprime_div_gcd_div_gcd hg) w w'
  have hm : j*g*((l/g)*(l'/g))*g = j*l*l' := by
    calc
      _ = j*(g*(l/g))*(g*(l'/g)) := by ring
      _ = _ := by rw [he, hf]
  rw [hm, mul_assoc j g (l/g), mul_assoc j g (l'/g), he, hf] at eh
  exact (complete_cells a H hj hl hl' w w').trans eh

def liftNorm (a : ℤ) (H M u : ℕ) (w : ℕ → ℕ → ℂ) : ℝ :=
  Real.sqrt (∑ x ∈ range M, ‖liftSum a H M u w x‖^2)

theorem norm_complete_le (a : ℤ) (H : ℕ) {j l l' : ℕ}
    (hj : 0 < j) (hl : 0 < l) (hl' : 0 < l') (w w' : ℕ → ℕ → ℂ) :
    let g := l.gcd l'
    let M := j*g
    ‖complete a H j l l' w w'‖ ≤
      (g:ℝ) * (liftNorm a H M (l/g) w * liftNorm a H M (l'/g) w') := by
  dsimp
  rw [complete_eq_lift a H hj hl hl', norm_mul, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  simp only [norm_mul, RCLike.norm_conj]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

end GBLin.SplitGeo

end

end

/- SplitGeoPhase -/
section

/-!
Factorization of the phase and completion of the unrestricted lift parameter.
The integer Bezout splitting follows the additive-character CRT argument in
Conjectures.Goldbach.B13InnerLowNearAndEndpointSaving.
-/

noncomputable section
namespace GBLin.SplitGeo
open Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom Finset

variable {L n : ℕ}

theorem isUnit_gcdB (hc : L.Coprime n) : IsUnit (L.gcdB n : ZMod L) := by
  have ht := congrArg (fun t : ℤ => (t : ZMod L)) (Nat.gcd_eq_gcd_ab L n)
  rw [hc.gcd_eq_one] at ht
  push_cast at ht
  rw [ZMod.natCast_self, zero_mul, zero_add] at ht
  exact ⟨⟨_, n, (mul_comm _ _).trans ht.symm, ht.symm⟩, rfl⟩

theorem isUnit_gcdA (hc : L.Coprime n) : IsUnit (L.gcdA n : ZMod n) := by
  have ht : (L : ZMod n) * (L.gcdA n : ZMod n) = 1 := by
    rw [CharP.intCast_mul_natCast_gcdA_eq_gcd, hc.gcd_eq_one, Nat.cast_one]
  exact ⟨⟨_, L, (mul_comm _ _).trans ht, ht⟩, rfl⟩

variable [NeZero L] [NeZero n]

theorem phase_split_int (hc : L.Coprime n) (z : ℤ) :
    phase (z : ZMod (L*n)) =
      phase ((L.gcdB n : ZMod L) * (z : ZMod L)) *
      phase ((L.gcdA n : ZMod n) * (z : ZMod n)) := by
  have hb : (L : ℂ) * (L.gcdA n : ℂ) + (n : ℂ) * (L.gcdB n : ℂ) = 1 := by
    have ht := Nat.gcd_eq_gcd_ab L n
    rw [hc.gcd_eq_one, Nat.cast_one] at ht
    exact_mod_cast ht.symm
  unfold phase
  rw [← Int.cast_mul, ← Int.cast_mul, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe,
    ZMod.stdAddChar_coe, ← Complex.exp_add]
  congr 1
  push_cast
  have hL : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp
  linear_combination -(z:ℂ) * hb

private def angle {q : ℕ} (a : ℤ) (k h : ℕ) (r x : ZMod q) : ZMod q :=
  (a:ZMod q) * r * ((k : ZMod q)*x + (h : ZMod q)*x⁻¹)

private theorem angle_cast {m q d : ℕ} (a : ℤ) (k h : ℕ) (r : ZMod q)
    (hd : d.Coprime m) (hq : q ∣ m) :
    angle a k h r d = r * ((a * ((k:ℤ)*d + h*d.gcdA m) : ℤ) : ZMod q) := by
  rw [angle, inv_from_ab hd hq]
  push_cast
  ring

private theorem phase_split (hc : L.Coprime n) (a : ℤ) (k h d : ℕ)
    (hd : d.Coprime (L*n)) :
    phase (angle a k h (1 : ZMod (L*n)) d) =
      phase (angle a k h (L.gcdB n : ZMod L) d) *
      phase (angle a k h (L.gcdA n : ZMod n) d) := by
  rw [angle_cast a k h _ hd dvd_rfl, one_mul,
    angle_cast a k h _ hd (dvd_mul_right L n), angle_cast a k h _ hd (dvd_mul_left n L),
    phase_split_int hc]

omit [NeZero L] in
private theorem sum_shift (hc : L.Coprime n) (x : ℕ) (F : ZMod n → ℂ) :
    (∑ t ∈ range n, F ((x:ZMod n) + (L:ZMod n) * (t:ZMod n))) = ∑ z : ZMod n, F z := by
  rw [sum_nat_mod n (fun t => F ((x:ZMod n) + (L:ZMod n) * t))]
  refine sum_bij (fun t _ => (x:ZMod n) + (L:ZMod n) * t)
    (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i _ j _ hij
    exact ((ZMod.isUnit_iff_coprime _ _).mpr hc).mul_right_inj.mp (add_left_cancel hij)
  · intro t _
    refine ⟨(L:ZMod n)⁻¹ * (t - x), mem_univ _, ?_⟩
    rw [← mul_assoc, ZMod.coe_mul_inv_eq_one _ hc, one_mul, add_sub_cancel]

private theorem sum_filter_units (F : ZMod n → ℂ) :
    (∑ z : ZMod n, if IsUnit z then F z else 0) =
      ∑ t : (ZMod n)ˣ, F t := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun t _ => (t:ZMod n)) (fun t _ => mem_filter.mpr ⟨mem_univ _, t.isUnit⟩)
    (fun _ _ _ _ h => Units.ext h) ?_ (fun _ _ => rfl)
  intro t ht
  obtain ⟨w, hw⟩ := (mem_filter.mp ht).2
  exact ⟨w, mem_univ _, hw⟩

def kl (b c : ZMod n) : ℂ :=
  ∑ z : (ZMod n)ˣ, phase ((z:ZMod n)*b + (↑z⁻¹:ZMod n)*c)

def coeff (a : ℤ) (w : ℕ → ℕ → ℂ) (r : ZMod n) (k h : ℕ) : ℂ :=
  w k h * kl ((a:ZMod n)*r*(k:ZMod n)) ((a:ZMod n)*r*(h:ZMod n))

private theorem sum_angle (a : ℤ) (k h : ℕ) (r : ZMod n) :
    (∑ z : ZMod n, if IsUnit z then phase (angle a k h r z) else 0) =
    kl ((a:ZMod n)*r*(k:ZMod n)) ((a:ZMod n)*r*(h:ZMod n)) := by
  rw [sum_filter_units (fun z => phase (angle a k h r z)), kl]
  refine sum_congr rfl fun z _ => congrArg phase ?_
  rw [angle, ZMod.inv_coe_unit]
  ring

private theorem cell_split (hc : L.Coprime n) (a : ℤ) (H : ℕ) (w : ℕ → ℕ → ℂ)
    (x t : ℕ) (hx : x.Coprime L) :
    cell a H w (L*n) (x + L*t) =
      ∑ k ∈ Icc 1 H, ∑ h ∈ Icc 1 H, (w k h * phase (angle a k h (L.gcdB n : ZMod L) x)) *
        (if IsUnit ((x:ZMod n) + (L:ZMod n) * (t:ZMod n)) then
          phase (angle a k h (L.gcdA n : ZMod n) ((x:ZMod n) + (L:ZMod n) * (t:ZMod n)))
        else 0) := by
  have hx' := (Nat.coprime_add_mul_left_left x L t).mpr hx
  have hu : IsUnit ((x:ZMod n) + (L:ZMod n) * (t:ZMod n)) ↔ (x + L*t).Coprime n := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.isUnit_iff_coprime]
  by_cases ht : (x + L*t).Coprime n
  · have hd := hx'.mul_right ht
    simp only [cell, NeZero.ne (L*n), ↓reduceDIte]
    rw [ite_eq_left hd]
    refine sum_congr rfl fun k _ => sum_congr rfl fun h _ => ?_
    have he := phase_split hc a k h (x+L*t) hd
    simp only [angle, mul_one, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, add_zero] at he
    rw [ite_eq_left (hu.mpr ht), Nat.cast_add, Nat.cast_mul, he, mul_assoc (w k h)]
    rfl
  · have hd : ¬ (x + L*t).Coprime (L*n) := fun h => ht (Nat.coprime_mul_iff_right.mp h).2
    simp [cell_zero a H w hd, hu, ht]

theorem cell_lift_eq (hc : L.Coprime n) (a : ℤ) (H : ℕ) (w : ℕ → ℕ → ℂ)
    (x : ℕ) (hx : x.Coprime L) :
    (∑ t ∈ range n, cell a H w (L*n) (x + L*t)) =
      ∑ k ∈ Icc 1 H, ∑ h ∈ Icc 1 H,
        coeff a w (L.gcdA n : ZMod n) k h *
          phase ((a:ZMod L)*(L.gcdB n:ZMod L)*((k:ZMod L)*(x:ZMod L)+(h:ZMod L)*(x:ZMod L)⁻¹)) := by
  simp_rw [fun t => cell_split hc a H w x t hx]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [← mul_sum,
    sum_shift hc x (fun z => if IsUnit z then phase (angle a k h (L.gcdA n : ZMod n) z) else 0),
    sum_angle, coeff, mul_right_comm]
  rfl

end GBLin.SplitGeo

end

end

/- SplitGeoWeil -/
section

/-!
The second moment of the coefficient left over after completion. The reduction of
the Kloosterman sum to the public Weil bound and the divisor averaging argument
are adapted from GeomWeil and GeomECollisions in
Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.
-/

noncomputable section
namespace GBLin.SplitGeo
open Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom Finset

private theorem sum_factors (H d : ℕ) :
    (∑ k ∈ Icc 1 H, if d ∣ k then d else 0) ≤ H := by
  have hc : ((Icc 1 H).filter (fun k => d ∣ k)).card ≤ H / d := by
    refine (card_le_card_of_injOn (fun k => k / d) ?_ ?_).trans
      (show (Ioc 0 (H / d)).card ≤ _ by rw [Nat.card_Ioc, Nat.sub_zero])
    · intro k hk
      obtain ⟨hk,hd⟩ := mem_filter.mp hk
      obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
      refine mem_Ioc.mpr ⟨?_,Nat.div_le_div_right hk₂⟩
      by_contra! h
      have h₁ := Nat.div_mul_cancel hd
      rw [Nat.eq_zero_of_le_zero h, zero_mul] at h₁
      omega
    · intro k hk j hj he
      dsimp only at he
      have h₁ := Nat.div_mul_cancel (mem_filter.mp hk).2
      rw [he, Nat.div_mul_cancel (mem_filter.mp hj).2] at h₁
      exact h₁.symm
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  exact (Nat.mul_le_mul_left d hc).trans (Nat.mul_div_le H d)

private theorem weil_sum_gcd (H : ℕ) {q : ℕ} (hq : 0 < q) :
    (∑ k ∈ Icc 1 H, (q.gcd k : ℝ)) ≤ (q.divisors.card:ℝ) * H := by
  have hn : (∑ k ∈ Icc 1 H, q.gcd k) ≤ q.divisors.card * H := by
    calc
      _ ≤ ∑ k ∈ Icc 1 H, ∑ d ∈ q.divisors, if d ∣ k then d else 0 := by
        refine sum_le_sum fun k _ => ?_
        have hd := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q k,hq.ne'⟩
        exact le_trans (le_of_eq (ite_eq_left (Nat.gcd_dvd_right q k)).symm)
          (single_le_sum (f := fun d => if d ∣ k then d else 0) (fun _ _ => Nat.zero_le _) hd)
      _ ≤ _ := by
        rw [sum_comm]
        simpa only [smul_eq_mul] using sum_le_card_nsmul q.divisors
          (fun d => ∑ k ∈ Icc 1 H, if d ∣ k then d else 0) H
          (fun d _ => sum_factors H d)
  exact_mod_cast hn

variable {q : ℕ} [NeZero q]

private theorem kl_sq (b c : ZMod q) :
    ‖kl b c‖^2 ≤ (q.divisors.card:ℝ)^2 * ((b.val.gcd q:ℝ)*(q:ℝ)) := by
  have hw := Conjectures.SieveParity.KloostermanGeneralWeilBound q b.val c.val (NeZero.pos q)
  dsimp only at hw
  rw [dite_eq_right (NeZero.ne q)] at hw
  have hk : ‖kl b c‖ ≤
      (q.divisors.card:ℝ) * Real.sqrt (((b.val.gcd c.val).gcd q:ℝ)*(q:ℝ)) := by
    refine le_trans (le_of_eq ?_) hw
    congr 1
    unfold kl
    refine sum_congr rfl fun u _ => ?_
    have he : (u:ZMod q) * b + (↑u⁻¹:ZMod q) * c =
        (((b.val * (u:ZMod q).val + c.val * (↑u⁻¹:ZMod q).val : ℕ):ℤ):ZMod q) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring
    rw [phase, he, ZMod.stdAddChar_coe]
    push_cast
    rw [mul_div_assoc]
  have hd : ((b.val.gcd c.val).gcd q:ℝ) ≤ (b.val.gcd q:ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right b.val (NeZero.pos q))
      (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
  refine (pow_le_pow_left₀ (norm_nonneg _) hk 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  gcongr

private theorem gcd_coef (a : ℤ) (k : ℕ) (r : ZMod q) (hr : IsUnit r) :
    ((a:ZMod q)*r*(k:ZMod q)).val.gcd q ≤ a.natAbs.gcd q * q.gcd k := by
  obtain ⟨s,hs,he⟩ : ∃ s : ZMod q, IsUnit s ∧
      (a:ZMod q)*r*(k:ZMod q) = s * ((a.natAbs * k : ℕ) : ZMod q) := by
    rcases Int.natAbs_eq a with ha|ha
    · refine ⟨r,hr,?_⟩
      conv_lhs => rw [ha]
      rw [Int.cast_natCast, Nat.cast_mul]
      ring
    · refine ⟨-r,hr.neg,?_⟩
      conv_lhs => rw [ha]
      rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul]
      ring
  rw [he, ZMod.val_mul, (Nat.mod_modEq _ _).gcd_eq]
  have hc : s.val.Coprime q := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact hs
  rw [hc.gcd_mul_left_cancel, ZMod.val_natCast, (Nat.mod_modEq _ _).gcd_eq,
      Nat.gcd_comm (a.natAbs*k) q, Nat.gcd_comm a.natAbs q]
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (NeZero.pos q))
    (Nat.gcd_pos_of_pos_left _ (NeZero.pos q))) (gcd_mul_dvd_mul_gcd q a.natAbs k)

theorem coeff_sq (a : ℤ) (H : ℕ) (w : ℕ → ℕ → ℂ) (hw : ∀ k h, ‖w k h‖ ≤ 1)
    (r : ZMod q) (hr : IsUnit r) :
    (∑ k ∈ Icc 1 H, ∑ h ∈ Icc 1 H, ‖coeff a w r k h‖^2) ≤
      (q.divisors.card:ℝ)^3 * (q:ℝ) * a.natAbs.gcd q * (H:ℝ)^2 := by
  let C := (q.divisors.card:ℝ)^2 * q * a.natAbs.gcd q
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ k ∈ Icc 1 H, ∑ _h ∈ Icc 1 H, C * (q.gcd k:ℝ) := by
      refine sum_le_sum fun k _ => sum_le_sum fun h _ => ?_
      rw [coeff, norm_mul]
      refine (pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left (norm_nonneg _) (hw k h)) 2).trans ((kl_sq _ _).trans ?_)
      have hi : (((a:ZMod q)*r*(k:ZMod q)).val.gcd q : ℝ) ≤
          (a.natAbs.gcd q:ℝ) * q.gcd k := by exact_mod_cast gcd_coef a k r hr
      calc
        _ ≤ (q.divisors.card:ℝ)^2 * ((a.natAbs.gcd q:ℝ)*q.gcd k*q) := by gcongr
        _ = _ := by unfold C; ring
    _ = (H:ℝ) * (C * ∑ k ∈ Icc 1 H, (q.gcd k:ℝ)) := by
      simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_sum]
    _ ≤ (H:ℝ) * (C * ((q.divisors.card:ℝ) * H)) := by
      have := weil_sum_gcd H (NeZero.pos q)
      gcongr
    _ = _ := by unfold C; ring

end GBLin.SplitGeo

end

end

/- SplitGeoFreq -/
section

/-! One-coordinate orthogonality with collisions for a non-primitive frequency.
The phase convention and orthogonality relation are from the TauFourier module of Dwork.Tau. -/

noncomputable section
namespace GBLin.SplitGeo
open Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom Finset
open scoped ComplexConjugate

variable {L : ℕ} [NeZero L]

private theorem parseval_phase (c : ZMod L → ℂ) :
    ∑ t : ZMod L, ‖∑ k : ZMod L, c k * phase (k*t)‖^2 =
      (L:ℝ) * ∑ k : ZMod L, ‖c k‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, ← Complex.mul_conj']
  have he (k h t : ZMod L) : c k * phase (k*t) * conj (c h * phase (h*t)) =
      c k * conj (c h) * phase ((k-h)*t) := by
    have hc : conj (phase (h*t)) = phase (-(h*t)) := (AddChar.map_neg_eq_conj _ _).symm
    rw [map_mul, hc, sub_mul, sub_eq_add_neg, phase_add]
    ring
  simp only [map_sum, sum_mul_sum, he]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, phase_orthog, sub_eq_zero, mul_ite, mul_zero]
  rw [sum_ite_eq, ite_eq_left (mem_univ _), mul_comm]

private theorem freq_card {H : ℕ} (a : ℤ) {v : ZMod L} (hv : IsUnit v) (x : ZMod L) :
    L * ((Icc 1 H).filter (fun k : ℕ => (a:ZMod L) * v * k = x)).card ≤
      L + H * a.natAbs.gcd L := by
  let d := L.gcd a.natAbs
  let m := L / d
  have hL : 0 < L := NeZero.pos _
  have he : m * d = L := Nat.div_mul_cancel (Nat.gcd_dvd_left L a.natAbs)
  have hc : ((Icc 1 H).filter (fun k : ℕ => (a:ZMod L) * v * k = x)).card ≤ H/m+1 := by
    refine (card_le_card_of_injOn (t := range (H/m+1)) (fun k => k / m) ?_ ?_).trans_eq
      (card_range _)
    · intro k hk
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_Icc.mp (mem_filter.mp hk).1).2))
    · intro k hk j hj ht
      have hr := (mem_filter.mp hk).2.trans (mem_filter.mp hj).2.symm
      change (a:ZMod L) * v * k = (a:ZMod L) * v * j at hr
      rw [mul_right_comm, mul_right_comm _ v] at hr
      have ha := hv.mul_right_cancel hr
      have hh : (a.natAbs:ZMod L) * k = (a.natAbs:ZMod L) * j := by
        rcases Int.natAbs_eq a with h|h
        · rw [h, Int.cast_natCast] at ha
          exact ha
        · rw [h, Int.cast_neg, Int.cast_natCast, neg_mul, neg_mul, neg_inj] at ha
          exact ha
      rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff] at hh
      have hm : k % m = j % m := Nat.ModEq.cancel_left_div_gcd hL hh
      change k / m = j / m at ht
      exact (Nat.div_add_mod k m).symm.trans (by rw [ht, hm, Nat.div_add_mod])
  calc
    _ ≤ L * (H/m+1) := Nat.mul_le_mul_left _ hc
    _ = L + H/m*m*d := by rw [mul_add, mul_one, mul_assoc, he]; ring
    _ ≤ L + H*d := Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.div_mul_le_self H m)) _
    _ = _ := by rw [Nat.gcd_comm a.natAbs]

private lemma norm_sum_sq (s : Finset ℕ) (b : ℕ → ℂ) :
    ‖∑ i ∈ s, b i‖^2 ≤ (s.card:ℝ) * ∑ i ∈ s, ‖b i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using (sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖b i‖))

private theorem orthog_inner {H : ℕ} (a : ℤ) (r : ZMod L) (hr : IsUnit r) (b : ℕ → ℂ) :
    (∑ t : ZMod L, ‖∑ k ∈ Icc 1 H, b k * phase ((a:ZMod L)*r*(k:ZMod L)*t)‖ ^ 2) ≤
      ((L:ℝ)+(H:ℝ)*a.natAbs.gcd L) * (∑ k ∈ Icc 1 H, ‖b k‖^2) := by
  let F (k : ℕ) := (a:ZMod L) * r * k
  let s (x : ZMod L) := (Icc 1 H).filter (fun k : ℕ => F k = x)
  let c (x : ZMod L) := ∑ k ∈ s x, b k
  have he (t : ZMod L) : (∑ k ∈ Icc 1 H, b k * phase ((a:ZMod L)*r*(k:ZMod L)*t)) =
      ∑ x : ZMod L, c x * phase (x*t) := by
    rw [← sum_fiberwise (Icc 1 H) F]
    refine sum_congr rfl fun x _ => ?_
    unfold c
    rw [sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have hv : F k = x := (mem_filter.mp hk).2
    change b k * phase (F k*t) = _
    rw [hv]
  simp_rw [he]
  rw [parseval_phase, mul_sum, ← sum_fiberwise (Icc 1 H) F (fun k => ‖b k‖^2), mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hm : (L:ℝ) * ((s x).card:ℝ) ≤ (L:ℝ) + (H:ℝ) * a.natAbs.gcd L := by
    exact_mod_cast freq_card (H := H) a hr x
  refine (mul_le_mul_of_nonneg_left (norm_sum_sq (s x) b) (Nat.cast_nonneg L)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hm (by positivity)

theorem orthog {q H : ℕ} [NeZero q] (a : ℤ) (r : ZMod q) (hr : IsUnit r)
    (b : ℕ → ℕ → ℂ) :
    (∑ t : ZMod q, ‖∑ k ∈ Icc 1 H, ∑ h ∈ Icc 1 H,
      b k h * phase ((a:ZMod q)*r*((k:ZMod q)*t + (h:ZMod q)*t⁻¹))‖ ^2) ≤
    (H:ℝ)*((q:ℝ)+(H:ℝ)*a.natAbs.gcd q)*(∑ k ∈ Icc 1 H, ∑ h ∈ Icc 1 H, ‖b k h‖^2) := by
  let W (t : ZMod q) (h : ℕ) := ∑ k ∈ Icc 1 H, b k h * phase ((a:ZMod q)*r*(k:ZMod q)*t)
  have he (t : ZMod q) : (∑ k ∈ Icc 1 H, ∑ h ∈ Icc 1 H,
      b k h * phase ((a:ZMod q)*r*((k:ZMod q)*t + (h:ZMod q)*t⁻¹))) =
      ∑ h ∈ Icc 1 H, W t h * phase ((a:ZMod q)*r*(h:ZMod q)*t⁻¹) := by
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    unfold W
    rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_add, phase_add, ← mul_assoc _ (k:ZMod q), ← mul_assoc _ (h:ZMod q), mul_assoc (b k h)]
  simp_rw [he]
  calc
    _ ≤ ∑ t : ZMod q, (H:ℝ) * ∑ h ∈ Icc 1 H, ‖W t h‖^2 := by
      refine sum_le_sum fun t _ => (norm_sum_sq _ _).trans_eq ?_
      simp only [Nat.card_Icc, Nat.add_sub_cancel, norm_mul, norm_phase, mul_one]
    _ = (H:ℝ) * ∑ h ∈ Icc 1 H, ∑ t : ZMod q, ‖W t h‖^2 := by
      rw [← mul_sum, sum_comm]
    _ ≤ (H:ℝ) * ∑ h ∈ Icc 1 H, ((q:ℝ)+(H:ℝ)*a.natAbs.gcd q) *
        ∑ k ∈ Icc 1 H, ‖b k h‖^2 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun h _ => ?_) (by positivity)
      exact orthog_inner a r hr (fun k => b k h)
    _ = _ := by
      rw [← mul_sum, ← mul_assoc, sum_comm]

end GBLin.SplitGeo

end

end

/- SplitGeoSmoothPart -/
section

/-! Splitting off the factor supported on primes dividing the base modulus. -/

namespace GBLin.SplitGeo

def part (M u : ℕ) : ℕ := Nat.gcd u (M ^ u)

def rest (M u : ℕ) : ℕ := u / part M u

theorem part_rest {M u : ℕ} (_hM : 0 < M) (hu : 0 < u) :
    part M u * rest M u = u ∧ (M * part M u).Coprime (rest M u) := by
  have he : part M u * rest M u = u :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left u (M ^ u))
  refine ⟨he, ?_⟩
  by_contra hn
  obtain ⟨p, hp, h₁, h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hM : p ∣ M := (hp.dvd_mul.mp h₁).elim id
    (fun h => hp.dvd_of_dvd_pow (h.trans (Nat.gcd_dvd_right u (M ^ u))))
  have hd : p ^ u.factorization p ∣ part M u := Nat.dvd_gcd
    ((hp.pow_dvd_iff_le_factorization hu.ne').mpr le_rfl)
    ((pow_dvd_pow_of_dvd hM _).trans (pow_dvd_pow M (Nat.factorization_lt p hu.ne').le))
  have ht : p ^ (u.factorization p + 1) ∣ u := by
    rw [pow_succ]
    exact (Nat.mul_dvd_mul hd h₂).trans (dvd_of_eq he)
  exact Nat.not_succ_le_self _ ((hp.pow_dvd_iff_le_factorization hu.ne').mp ht)

end GBLin.SplitGeo

end

/- SplitGeoLift -/
section

/-!
An unnormalized second moment over the shared residue. The factors supported
on primes dividing the base are treated by Cauchy before invoking the complete
sum estimate on the complementary modulus.
-/

noncomputable section
namespace GBLin.SplitGeo
open Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom Finset

theorem coprime_lift_sq {L n : ℕ} (hL : 0 < L) (hn : 0 < n) (hc : L.Coprime n)
    (a : ℤ) (H : ℕ) (w : ℕ → ℕ → ℂ) (hw : ∀ k h, ‖w k h‖ ≤ 1) :
    (∑ x ∈ range L, ‖liftSum a H L n w x‖^2) ≤
      (H:ℝ) * ((L:ℝ) + (H:ℝ) * a.natAbs.gcd L) *
        ((n.divisors.card:ℝ)^3 * (n:ℝ) * a.natAbs.gcd n * (H:ℝ)^2) := by
  have : NeZero L := ⟨hL.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  let b := coeff a w (L.gcdA n : ZMod n)
  let F (t : ZMod L) := ∑ k ∈ Icc 1 H, ∑ h ∈ Icc 1 H,
    b k h * phase ((a:ZMod L)*(L.gcdB n:ZMod L)*((k:ZMod L)*t + (h:ZMod L)*t⁻¹))
  calc
    _ ≤ ∑ x ∈ range L, ‖F x‖^2 := by
      refine sum_le_sum fun x _ => ?_
      by_cases hx : x.Coprime L
      · exact le_of_eq (congrArg (fun z : ℂ => ‖z‖^2) (cell_lift_eq hc a H w x hx))
      · have hz (t : ℕ) : cell a H w (L*n) (x + L*t) = 0 := by
          refine cell_zero a H w fun hc' => hx ?_
          exact (Nat.coprime_add_mul_left_left x L t).mp (Nat.coprime_mul_iff_right.mp hc').1
        simp only [liftSum, hz, sum_const_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
        positivity
    _ = ∑ t : ZMod L, ‖F t‖^2 := sum_nat_mod L (fun t => ‖F t‖^2)
    _ ≤ _ := (orthog (H := H) a _ (isUnit_gcdB hc) b).trans
      (mul_le_mul_of_nonneg_left (coeff_sq a H w hw _ (isUnit_gcdA hc)) (by positivity))

theorem liftSum_rect (a : ℤ) (H M d n : ℕ) (w : ℕ → ℕ → ℂ) (x : ℕ) :
    liftSum a H M (d*n) w x =
      ∑ t ∈ range d, liftSum a H (M*d) n w (x+M*t) := by
  unfold liftSum
  rw [sum_rect d n]
  simp only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]

theorem liftNorm_split (a : ℤ) (H M d n : ℕ) (w : ℕ → ℕ → ℂ) :
    liftNorm a H M (d*n) w ^ 2 ≤
      (d:ℝ) * ∑ y ∈ range (M*d), ‖liftSum a H (M*d) n w y‖^2 := by
  rw [liftNorm, Real.sq_sqrt (by positivity), sum_rect M d, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [liftSum_rect]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq (range d) (fun _ => (1:ℝ))
    (fun t => ‖liftSum a H (M*d) n w (x + M*t)‖)

private theorem cost_mono (A M H : ℕ) {d : ℕ} (hd : 0 < d) (hM : 0 < M) :
    ((M*d:ℕ):ℝ) + (H:ℝ) * A.gcd (M*d) ≤
    (d:ℝ) * ((M:ℝ) + (H:ℝ)*A.gcd M) := by
  have hg : A.gcd (M*d) ≤ A.gcd M * d := by
    refine Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hM) hd) ?_
    exact (gcd_mul_dvd_mul_gcd A M d).trans (mul_dvd_mul_left _ (Nat.gcd_dvd_right A d))
  have h' : (A.gcd (M*d):ℝ) ≤ (A.gcd M:ℝ) * d := by exact_mod_cast hg
  rw [Nat.cast_mul]
  calc
    _ ≤ (M:ℝ)*d + (H:ℝ) * ((A.gcd M:ℝ) * d) := by gcongr
    _ = _ := by ring

theorem liftNorm_sq {M u : ℕ} (hM : 0 < M) (hu : 0 < u)
    (a : ℤ) (H : ℕ) (w : ℕ → ℕ → ℂ) (hw : ∀ k h, ‖w k h‖ ≤ 1) :
    liftNorm a H M u w ^ 2 ≤
      ((rest M u).divisors.card:ℝ)^3 *
        ((u:ℝ)*(part M u:ℝ)*a.natAbs.gcd (rest M u)) *
        ((H:ℝ)^3 * ((M:ℝ)+(H:ℝ)*a.natAbs.gcd M)) := by
  let d := part M u
  let n := rest M u
  obtain ⟨he, hc⟩ := part_rest hM hu
  have hd : 0 < d := Nat.pos_of_mul_pos_right (he.symm ▸ hu : 0 < d*n)
  have hn : 0 < n := Nat.pos_of_mul_pos_left (he.symm ▸ hu : 0 < d*n)
  have hs := liftNorm_split a H M d n w
  rw [show d*n = u from he] at hs
  refine hs.trans ((mul_le_mul_of_nonneg_left
    (coprime_lift_sq (Nat.mul_pos hM hd) hn hc a H w hw) (Nat.cast_nonneg d)).trans ?_)
  have h₁ := cost_mono a.natAbs M H hd hM
  have h₂ : (u:ℝ) = (d:ℝ)*n := by exact_mod_cast (show u = d*n from he.symm)
  calc
    _ ≤ (d:ℝ) * ((H:ℝ) * ((d:ℝ) * ((M:ℝ) + (H:ℝ)*a.natAbs.gcd M)) *
        ((n.divisors.card:ℝ)^3 * (n:ℝ) * a.natAbs.gcd n * (H:ℝ)^2)) := by gcongr
    _ = _ := by
      rw [h₂]
      dsimp only [d, n]
      ring

end GBLin.SplitGeo

end

end

/- SplitGeoAggPrice -/
section

/-! Price per complete residue sum after extracting the common denominator. -/

noncomputable section
namespace GBLin.SplitGeo

def charge (A H j l l' : ℕ) : ℝ :=
  let g := Nat.gcd l l'
  let M := j*g
  let F := fun (u : ℕ) => Real.sqrt ((u:ℝ)*(part M u:ℝ)* Nat.gcd A (rest M u))
  (g:ℝ) * F (l/g) * F (l'/g) * (H:ℝ)^3 * ((M:ℝ) + (H:ℝ)*A.gcd M)

theorem charge_nonneg (A H j l l' : ℕ) : 0 ≤ charge A H j l l' := by
  unfold charge
  dsimp only
  positivity

end GBLin.SplitGeo

end

end

/- SplitGeoSmoothSum -/
section

/-! Averaging the smooth part. The finite Euler product for divisors of
`M ^ Y` suffices, since each `part M u` with `u ≤ Y` divides this power. -/

noncomputable section
namespace GBLin.SplitGeo
open Finset ArithmeticFunction

private def invRoot : ArithmeticFunction ℝ where
  toFun n := (Real.sqrt n)⁻¹
  map_zero' := by simp

private theorem invRoot_mul (m n : ℕ) : invRoot (m*n) = invRoot m * invRoot n := by
  change (Real.sqrt ((m*n : ℕ) : ℝ))⁻¹ = (Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹
  rw [Nat.cast_mul, Real.sqrt_mul (by positivity), mul_inv]

private theorem invRoot_geom {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ d ∈ (p^k).divisors, invRoot d) ≤ 4 := by
  have h : invRoot p ≤ 3/4 := by
    change (Real.sqrt p)⁻¹ ≤ 3/4
    have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
    have hr : (4:ℝ)/3 ≤ Real.sqrt p :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < Real.sqrt p)]
    linarith
  have hpow (i : ℕ) : invRoot (p^i) = invRoot p ^ i := by
    induction i with
    | zero => simp [invRoot]
    | succ i ih => rw [pow_succ, invRoot_mul, ih, pow_succ]
  rw [Nat.sum_divisors_prime_pow hp]
  simp_rw [hpow]
  have h0 : 0 ≤ invRoot p := by change 0 ≤ (Real.sqrt p)⁻¹; positivity
  have hs := geom_sum_mul_neg (invRoot p) (k+1)
  have h1 := sum_nonneg (s := range (k+1)) (f := fun i => invRoot p ^ i)
    (fun _ _ => pow_nonneg h0 _)
  nlinarith [pow_nonneg h0 (k+1)]

private theorem smooth_bound {M Y : ℕ} (hM : 0 < M) (hY : 0 < Y) :
    (∑ d ∈ (M^Y).divisors, (Real.sqrt d)⁻¹) ≤ (M.divisors.card:ℝ)^2 := by
  have hv : invRoot.IsMultiplicative :=
    ⟨by simp [invRoot], fun {_ _} _ => invRoot_mul _ _⟩
  have hs := hv.mul isMultiplicative_zeta.natCast
  change (∑ d ∈ (M^Y).divisors, invRoot d) ≤ _
  rw [← coe_mul_zeta_apply, hs.multiplicative_factorization _ (pow_ne_zero Y hM.ne'),
    Nat.card_divisors hM.ne', Nat.cast_prod, ← prod_pow]
  have he := (M^Y).support_factorization.trans (Nat.primeFactors_pow M hY.ne')
  unfold Finsupp.prod
  rw [he]
  refine prod_le_prod₀ (fun p _ => ?_) (fun p hp => ?_)
  · dsimp only
    rw [coe_mul_zeta_apply]
    exact sum_nonneg fun _ _ => by change 0 ≤ (Real.sqrt _)⁻¹; positivity
  · dsimp only
    rw [coe_mul_zeta_apply]
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    refine (invRoot_geom hp _).trans ?_
    have hh : 2 ≤ ((M.factorization p + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (hp.factorization_pos_of_dvd hM.ne' hd)
    nlinarith

private lemma mass_multiples (Y l : ℕ) :
    (∑ u ∈ Icc 1 Y, if l ∣ u then (l : ℝ) else 0) ≤ Y := by
  have h : ((Icc 1 Y).filter (fun u => l ∣ u)).card ≤ Y / l := by
    rw [← Nat.card_multiples]
    refine card_le_card_of_injOn (fun u => u-1) ?_ ?_
    · intro u hu
      obtain ⟨hu,hd⟩ := mem_filter.mp hu
      obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hu
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega), by dsimp; rwa [Nat.sub_add_cancel hu₁]⟩
    · intro u hu v hv he
      have hu' := (mem_Icc.mp (mem_filter.mp hu).1).1
      have hv' := (mem_Icc.mp (mem_filter.mp hv).1).1
      dsimp at he
      omega
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact_mod_cast (Nat.mul_le_mul_right l h).trans (Nat.div_mul_le_self _ _)

private lemma part_le {M Y A u : ℕ} (hM : 0 < M) (hA : 0 < A)
    (hu : u ∈ Icc 1 Y) :
    Real.sqrt ((u:ℝ) * part M u * A.gcd (rest M u)) ≤
      Real.sqrt Y * ∑ d ∈ (M^Y).divisors, (Real.sqrt d)⁻¹ *
        ∑ t ∈ A.divisors, if d*t ∣ u then ((d*t : ℕ) : ℝ) else 0 := by
  obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hu
  let d := part M u
  let t := A.gcd (rest M u)
  have hd : d ∈ (M^Y).divisors := Nat.mem_divisors.mpr
    ⟨(Nat.gcd_dvd_right _ _).trans (pow_dvd_pow M hu₂), pow_ne_zero Y hM.ne'⟩
  have ht : t ∈ A.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hA.ne'⟩
  have hdt : d*t ∣ u :=
    (Nat.mul_dvd_mul_left d (Nat.gcd_dvd_right A (rest M u))).trans
      (dvd_of_eq (part_rest hM hu₁).1)
  have hs : (∑ t ∈ A.divisors, if d*t ∣ u then ((d*t : ℕ) : ℝ) else 0) ≥
      ((d*t : ℕ) : ℝ) := by
    simpa only [ite_eq_left hdt] using
      single_le_sum (f := fun t => if d*t ∣ u then ((d*t : ℕ) : ℝ) else 0)
        (fun _ _ => by split <;> positivity) ht
  have hrt : Real.sqrt t ≤ t := by
    have htp : 1 ≤ (t : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors ht
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hrd : 0 < Real.sqrt d := by have := Nat.pos_of_mem_divisors hd; positivity
  calc
    _ = Real.sqrt u * Real.sqrt d * Real.sqrt t := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    _ ≤ Real.sqrt Y * Real.sqrt d * t := by gcongr
    _ = Real.sqrt Y * ((Real.sqrt d)⁻¹ * ((d*t : ℕ) : ℝ)) := by
      rw [Nat.cast_mul]
      field_simp
      rw [Real.sq_sqrt (by positivity)]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (Real.sqrt d)⁻¹)).trans ?_
      refine single_le_sum (f := fun d : ℕ => (Real.sqrt d)⁻¹ *
        ∑ t ∈ A.divisors, if d*t ∣ u then ((d*t : ℕ) : ℝ) else 0) (fun _ _ => ?_) hd
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by split <;> positivity)


theorem part_divisor_sum {M Y A : ℕ} (hM : 0 < M) (hA : 0 < A) :
    (∑ u ∈ Icc 1 Y, Real.sqrt ((u:ℝ) * part M u * A.gcd (rest M u))) ≤
      (M.divisors.card:ℝ)^2 * A.divisors.card * Y * Real.sqrt Y := by
  obtain rfl | hY := Y.eq_zero_or_pos
  · simp
  calc
    _ ≤ ∑ u ∈ Icc 1 Y, Real.sqrt Y * ∑ d ∈ (M^Y).divisors, (Real.sqrt d)⁻¹ *
        ∑ t ∈ A.divisors, if d*t ∣ u then ((d*t : ℕ) : ℝ) else 0 :=
      sum_le_sum fun _ hu => part_le hM hA hu
    _ ≤ Real.sqrt Y * ∑ d ∈ (M^Y).divisors, (Real.sqrt d)⁻¹ *
        ∑ _ ∈ A.divisors, (Y : ℝ) := by
      rw [← mul_sum, sum_comm]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => ?_) (by positivity)
      rw [← mul_sum, sum_comm]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => mass_multiples Y (d*t))
        (by positivity)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← sum_mul]
      have hs := smooth_bound hM hY
      calc
        _ ≤ Real.sqrt Y * ((M.divisors.card:ℝ)^2 * (A.divisors.card * (Y:ℝ))) := by gcongr
        _ = _ := by ring

theorem part_sum (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X M Y A : ℕ}, 3 ≤ X → 0 < M → M ≤ 200000 * X^2 →
      Y ≤ X → 0 < A → A ≤ X →
      (∑ u ∈ Icc 1 Y, Real.sqrt ((u:ℝ) * (part M u:ℝ) * Nat.gcd A (rest M u))) ≤
        C * (X:ℝ)^ε * (Y:ℝ) * Real.sqrt Y := by
  have h : 0 < ε / 5 := by positivity
  obtain ⟨D,hD,hd⟩ := InverseCompletion.farey_divisors_card_le_rpow (ε/5) h
  have hD' : 0 < D := by linarith
  refine ⟨D^3 * ((200000:ℝ)^2)^(ε/5), by positivity, ?_⟩
  intro X M Y A _ hM hMX _ hA hAX
  refine (part_divisor_sum hM hA).trans ?_
  have hb : (M:ℝ)^2 * A ≤ (200000:ℝ)^2 * (X:ℝ)^5 := by
    have hm' : (M:ℝ) ≤ 200000 * (X:ℝ)^2 := by exact_mod_cast hMX
    calc
      _ ≤ (200000 * (X:ℝ)^2)^2 * X := by gcongr
      _ = _ := by ring
  have hu : ((M:ℝ)^2 * A)^(ε/5) ≤ ((200000:ℝ)^2)^(ε/5) * (X:ℝ)^ε := by
    refine (Real.rpow_le_rpow (by positivity) hb h.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (x := (X:ℝ)) (by positivity), show ((5:ℕ):ℝ)*(ε/5) = ε by push_cast; ring]
  have ht : (M.divisors.card:ℝ)^2 * A.divisors.card ≤
      D^3 * ((200000:ℝ)^2)^(ε/5) * (X:ℝ)^ε := by
    calc
      _ ≤ (D*(M:ℝ)^(ε/5))^2 * (D*(A:ℝ)^(ε/5)) := by
        have h₁ := hd M hM
        have h₂ := hd A hA
        gcongr
      _ = D^3 * ((M:ℝ)^2 * A)^(ε/5) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast_mul (by positivity), mul_comm ((2:ℕ):ℝ) (ε/5),
          Real.rpow_mul_natCast (by positivity)]
        ring
      _ ≤ _ := by rw [mul_assoc]; gcongr
  gcongr

end GBLin.SplitGeo

end

end

/- SplitGeoAgg -/
section

/-! Summation of the complete-residue estimate by the common denominator.
The harmonic bound follows the argument in the Fouvry-Iwaniec mean theorem,
MeanOuterSum. The geometric definitions and divisor estimates are imported
through SplitGeoDefs. -/

noncomputable section
namespace GBLin.SplitGeo
open Finset Dwork.Tau.Mean.Geom

private theorem div_quot_mem {n d U : ℕ} (hn : 0 < n) (hu : n ≤ U) (hd : d ∣ n) :
    n/d ∈ Icc 1 (U/d) :=
  mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn),
    Nat.div_le_div_right hu⟩

private theorem gcd_weighted {A : ℕ} (hA : 0 < A) (Y : ℕ) :
    (∑ j ∈ Icc 1 Y, (A.gcd j : ℝ)/j) ≤
      (A.divisors.card:ℝ) * ∑ t ∈ Icc 1 Y, 1/(t:ℝ) := by
  let f (j : ℕ) := (A.gcd j, j / A.gcd j)
  have he (j : ℕ) : (f j).1 * (f j).2 = j := Nat.mul_div_cancel' (Nat.gcd_dvd_right A j)
  calc
    _ ≤ ∑ p ∈ A.divisors ×ˢ Icc 1 Y, 1/(p.2:ℝ) := by
      apply sum_le_sum_of_injOn f
      · intro i _ j _ hij
        calc
          i = (f i).1 * (f i).2 := (he i).symm
          _ = j := by rw [hij, he]
      · intro p hp
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
        obtain ⟨h,h'⟩ := mem_Icc.mp hj
        exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left A j,hA.ne'⟩,
          mem_Icc.mpr ⟨(mem_Icc.mp (div_quot_mem h h' (Nat.gcd_dvd_right A j))).1,
            (Nat.div_le_self _ _).trans h'⟩⟩
      · intro j hj
        have hx : 0 < j := (mem_Icc.mp hj).1
        have hy : 0 < (f j).2 :=
          (mem_Icc.mp (div_quot_mem hx (le_refl j) (Nat.gcd_dvd_right A j))).1
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact_mod_cast (he j).le
      · intro p _ _; positivity
    _ = _ := by simp only [sum_product, sum_const, nsmul_eq_mul]

private theorem denom_sum (U : ℕ) (f : ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ g u v, 0 ≤ f g u v) :
    (∑ p ∈ Collisions.denoms U, f (p.1.gcd p.2) (p.1 / p.1.gcd p.2)
        (p.2 / p.1.gcd p.2)) ≤
    ∑ g ∈ Icc 1 U, ∑ u ∈ Icc 1 (U/g), ∑ v ∈ Icc 1 (U/g), f g u v := by
  let G (p : ℕ × ℕ) := p.1.gcd p.2
  have hg (p : ℕ × ℕ) (hp : p ∈ Collisions.denoms U) : G p ∈ Icc 1 U :=
    mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ (Collisions.left_pos hp),
      (Nat.le_of_dvd (Collisions.left_pos hp) (Nat.gcd_dvd_left _ _)).trans
        (Collisions.upper hp).2⟩
  rw [← sum_fiberwise_of_maps_to hg]
  refine sum_le_sum fun g _ => ?_
  rw [← sum_product']
  let F (p : ℕ × ℕ) := (p.1/g,p.2/g)
  have hd (p : ℕ × ℕ) (hp : G p = g) : g ∣ p.1 ∧ g ∣ p.2 :=
    hp ▸ show G p ∣ p.1 ∧ G p ∣ p.2 from ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
  have he (p : ℕ × ℕ) (hp : G p = g) : (g*(F p).1,g*(F p).2) = p :=
    Prod.ext (Nat.mul_div_cancel' (hd p hp).1) (Nat.mul_div_cancel' (hd p hp).2)
  apply sum_le_sum_of_injOn F
  · intro p hp z hz h
    exact (he p (mem_filter.mp hp).2).symm.trans
      ((congrArg (fun x : ℕ × ℕ => (g*x.1,g*x.2)) h).trans (he z (mem_filter.mp hz).2))
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_product.mp hm).2
    exact mem_product.mpr ⟨div_quot_mem (Collisions.left_pos hm) (Collisions.upper hm).2
      (hd p hp).1, div_quot_mem (Nat.zero_lt_of_lt h₁) h₂ (hd p hp).2⟩
  · intro p hp
    have hg' : p.1.gcd p.2 = g := (mem_filter.mp hp).2
    rw [hg']
  · exact fun _ _ _ => hf _ _ _

private def costF (A M u : ℕ) : ℝ :=
  Real.sqrt ((u:ℝ) * (part M u:ℝ) * Nat.gcd A (rest M u))

private theorem costF_nonneg (A M u : ℕ) : 0 ≤ costF A M u := Real.sqrt_nonneg _

private theorem price_single (A H U j : ℕ) :
    (∑ p ∈ Collisions.denoms U, charge A H j p.1 p.2 / j) ≤
      ∑ g ∈ Icc 1 U, (g:ℝ) * (∑ u ∈ Icc 1 (U/g), costF A (j*g) u)^2 * (H:ℝ)^3 *
        (((j*g:ℕ):ℝ) + (H:ℝ)*A.gcd (j*g)) / j := by
  let f : ℕ → ℕ → ℕ → ℝ := fun g u v =>
    (g:ℝ) * costF A (j*g) u * costF A (j*g) v * (H:ℝ)^3 *
      (((j*g:ℕ):ℝ) + (H:ℝ)*A.gcd (j*g)) / j
  refine (denom_sum U f (fun g u v => by unfold f costF; positivity)).trans_eq ?_
  refine sum_congr rfl fun g _ => ?_
  dsimp only [f]
  rw [sq, ← mul_assoc (g:ℝ)]
  simp only [← sum_div, ← sum_mul, ← mul_sum]

private theorem gcd_growth (A : ℕ) {j g : ℕ} (hj : 0 < j) (hg : 0 < g) :
    A.gcd (j*g) ≤ A.gcd j * g := by
  have hd := Nat.gcd_dvd_gcd_of_dvd_left (j*g) (dvd_mul_right A g)
  rw [Nat.gcd_mul_right] at hd
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hj) hg) hd

private theorem bound_g {A H U j g : ℕ} {D : ℝ} (hj : 0 < j) (hg : 0 < g)
    (hp : (∑ u ∈ Icc 1 (U/g), costF A (j*g) u) ≤ D * ((U/g:ℕ):ℝ) * Real.sqrt (U/g:ℕ)) :
    (g:ℝ) * (∑ u ∈ Icc 1 (U/g), costF A (j*g) u)^2 * (H:ℝ)^3 *
      (((j*g:ℕ):ℝ) + (H:ℝ)*A.gcd (j*g)) / j ≤
    D^2 * (U:ℝ)^3 * (H:ℝ)^2 * (H + (H:ℝ)^2 * ((A.gcd j:ℝ)/j)) * (1/(g:ℝ)) := by
  have h0 := sum_nonneg (s := Icc 1 (U/g)) (fun u _ => costF_nonneg A (j*g) u)
  have hs : (∑ u ∈ Icc 1 (U/g), costF A (j*g) u)^2 ≤ D^2 * ((U:ℝ)/g)^3 := by
    refine (pow_le_pow_left₀ h0 hp 2).trans ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) Nat.cast_div_le 3)
      (sq_nonneg _)
  have hgc : (A.gcd (j*g):ℝ) ≤ (A.gcd j:ℝ) * g := by exact_mod_cast gcd_growth A hj hg
  rw [Nat.cast_mul]
  calc
    _ ≤ (g:ℝ) * (D^2 * ((U:ℝ)/g)^3) * (H:ℝ)^3 *
        ((j:ℝ)*g + (H:ℝ)*((A.gcd j:ℝ)*g)) / j := by gcongr
    _ = _ := by
      have hg' : (g:ℝ) ≠ 0 := by positivity
      have hj' : (j:ℝ) ≠ 0 := by positivity
      field_simp

private theorem bound_raw {A H U Y : ℕ} {D : ℝ} (hA : 0 < A)
    (hp : ∀ j ∈ Icc 1 Y, ∀ g ∈ Icc 1 U,
      (∑ u ∈ Icc 1 (U/g), costF A (j*g) u) ≤ D * ((U/g:ℕ):ℝ) * Real.sqrt (U/g:ℕ)) :
    (∑ p ∈ Collisions.denoms U, ∑ j ∈ Icc 1 Y, charge A H j p.1 p.2 / j) ≤
      D^2 * (U:ℝ)^3 * (H:ℝ)^2 *
      ((Y:ℝ)*H + (H:ℝ)^2 * ((A.divisors.card:ℝ) * ∑ t ∈ Icc 1 Y, 1/(t:ℝ))) *
      (∑ t ∈ Icc 1 U, 1/(t:ℝ)) := by
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ Icc 1 Y, ∑ g ∈ Icc 1 U, D^2 * (U:ℝ)^3 * (H:ℝ)^2 *
        (H + (H:ℝ)^2 * ((A.gcd j:ℝ)/j)) * (1/(g:ℝ)) := by
      refine sum_le_sum fun j hj => (price_single A H U j).trans ?_
      exact sum_le_sum fun g hg =>
        bound_g (mem_Icc.mp hj).1 (mem_Icc.mp hg).1 (hp j hj g hg)
    _ = D^2 * (U:ℝ)^3 * (H:ℝ)^2 *
        ((Y:ℝ)*H + (H:ℝ)^2 * (∑ t ∈ Icc 1 Y, (A.gcd t:ℝ)/t)) *
        (∑ t ∈ Icc 1 U, 1/(t:ℝ)) := by
      simp_rw [← mul_sum]
      rw [← sum_mul, ← mul_sum, sum_add_distrib, sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, ← mul_sum]
    _ ≤ _ := by
      have h := gcd_weighted hA Y
      gcongr

private theorem harmonic_cost {η : ℝ} (he : 0 < η) {X T : ℕ}
    (ht : 1 ≤ T) (hu : (T:ℝ) ≤ 200000 * (X:ℝ)) :
    (∑ t ∈ Icc 1 T, 1/(t:ℝ)) ≤
      ((1 + η⁻¹) * (200000:ℝ)^η) * (X:ℝ)^η := by
  have hh := harmonic_le_one_add_log T
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  simp only [one_div]
  refine hh.trans ?_
  have h1 := Real.one_le_rpow (show (1:ℝ) ≤ T by exact_mod_cast ht) he.le
  calc
    _ ≤ (1 + η⁻¹) * (T:ℝ)^η :=
      (add_le_add h1 (Real.log_le_rpow_div (Nat.cast_nonneg T) he)).trans_eq (by ring)
    _ ≤ (1 + η⁻¹) * (200000 * (X:ℝ))^η :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hu he.le) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]

theorem charge_sum (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X U H A : ℕ} {B : ℝ},
      3 ≤ X → U ≤ X → 1 ≤ H → H^2 ≤ U → 1 ≤ B → B * H ≤ U →
      0 < A → A ≤ X →
      (∑ p ∈ Collisions.denoms U, ∑ j ∈ Icc 1 ⌊200000*B⌋₊, charge A H j p.1 p.2 / j)
        ≤ C * (X : ℝ)^ε * (U : ℝ)^4 * (H : ℝ)^2 := by
  let η := ε/5
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨D,hD,hpart⟩ := part_sum η hη
  obtain ⟨W,hW,hdiv⟩ := InverseCompletion.farey_divisors_card_le_rpow η hη
  let V := (1 + η⁻¹) * (200000:ℝ)^η
  have hV : 0 < V := by unfold V; positivity
  have hW' : 0 < W := zero_lt_one.trans_le hW
  refine ⟨D^2 * (200000 + W*V) * V, by positivity, ?_⟩
  intro X U H A B hX hU hH hHU hB hBU hA hAX
  let Y := ⌊200000*B⌋₊
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hu : 1 ≤ U := (one_le_pow₀ hH).trans hHU
  have huX : (U:ℝ) ≤ X := by exact_mod_cast hU
  have hbU : B ≤ U := (le_mul_of_one_le_right (by linarith)
    (show (1:ℝ) ≤ H by exact_mod_cast hH)).trans hBU
  have hy : 1 ≤ Y := Nat.le_floor (by push_cast; linarith)
  have hyb : (Y:ℝ) ≤ 200000*B := Nat.floor_le (by linarith)
  have hyx : (Y:ℝ) ≤ 200000*(X:ℝ) := hyb.trans (by gcongr; exact hbU.trans huX)
  have hym : (Y:ℝ) * H ≤ 200000 * U := by
    refine (mul_le_mul_of_nonneg_right hyb (Nat.cast_nonneg H)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hBU (by norm_num)
  have hh : (H:ℝ)^2 ≤ U := by exact_mod_cast hHU
  have hp (j : ℕ) (hj : j ∈ Icc 1 Y) (g : ℕ) (hg : g ∈ Icc 1 U) :
      (∑ u ∈ Icc 1 (U/g), costF A (j*g) u) ≤
        D * (X:ℝ)^η * ((U/g:ℕ):ℝ) * Real.sqrt (U/g:ℕ) := by
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    obtain ⟨hg₁,hg₂⟩ := mem_Icc.mp hg
    have hjX : j ≤ 200000 * X := hj₂.trans (by exact_mod_cast hyx)
    have hm : j*g ≤ 200000 * X^2 := by
      rw [sq, ← mul_assoc]
      exact Nat.mul_le_mul hjX (hg₂.trans hU)
    exact hpart hX (Nat.mul_pos hj₁ hg₁) hm ((Nat.div_le_self _ _).trans hU) hA hAX
  refine (bound_raw hA hp).trans ?_
  let Z := (X:ℝ)^η
  have hZ : 1 ≤ Z := Real.one_le_rpow hx hη.le
  have hz : 0 < Z := zero_lt_one.trans_le hZ
  have hdy : (A.divisors.card:ℝ) ≤ W*Z :=
    (hdiv A hA).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hAX) hη.le) hW'.le)
  have hty : (∑ t ∈ Icc 1 Y, 1/(t:ℝ)) ≤ V*Z := harmonic_cost hη hy hyx
  have htu : (∑ t ∈ Icc 1 U, 1/(t:ℝ)) ≤ V*Z := harmonic_cost hη hu (by linarith)
  have hsum : (Y:ℝ)*H + (H:ℝ)^2 * ((A.divisors.card:ℝ) * ∑ t ∈ Icc 1 Y, 1/(t:ℝ)) ≤
      (200000 + W*V) * U * Z^2 := by
    calc
      _ ≤ 200000 * U * Z^2 + (U:ℝ) * ((W*Z)*(V*Z)) := by
        refine add_le_add (hym.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hZ))) ?_
        gcongr
      _ = _ := by ring
  have heq : Z^5 = (X:ℝ)^ε := by
    unfold Z η
    rw [← Real.rpow_mul_natCast (by positivity)]
    push_cast
    ring_nf
  calc
    _ ≤ (D*Z)^2 * (U:ℝ)^3 * (H:ℝ)^2 * ((200000 + W*V)*U*Z^2) * (V*Z) := by
      gcongr
    _ = _ := by rw [← heq]; ring

end GBLin.SplitGeo

end

end

/- SplitGeoRowsBasic -/
section

/-!
Separate the ordered denominator pairs before testing the orbital kernel.
The frequency and collision conventions are those of GeomEExpand and
GeomECollisions in FouvryIwaniec1992Tau3ApAverage18over34.
-/

noncomputable section
namespace GBLin.SplitGeo
open Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom Finset MeasureTheory
open scoped ComplexConjugate
open Dwork.Tau.Mean.Geom.Collisions

private def pairCoeff (a : ℤ) (H : ℕ) (p : ℕ × ℕ) (α : ℕ → ℕ → ℂ) (n : ℤ) : ℂ :=
  ∑ z ∈ hits a H p n, α z.1 p.1 * conj (α z.2 p.2)

private lemma cSum_split (a : ℤ) (U H r : ℕ) (α : ℕ → ℕ → ℂ) (n : ℤ) :
    cSum a U H α r n = ∑ p ∈ divisors U r, pairCoeff a H p α n := by
  let f := fun z : (ℕ × ℕ) × (ℕ × ℕ) => (z.1.2, z.2.2)
  have hmap : ∀ z ∈ fibre a U H r n, f z ∈ divisors U r := by
    intro z hz
    obtain ⟨hz,hr,_⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨(mem_product.mp h₁).2,(mem_product.mp h₂).2⟩, hr⟩
  rw [cSum, ← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hp,hr⟩ := mem_filter.mp hp
  obtain ⟨hl,hl'⟩ := mem_product.mp hp
  unfold pairCoeff
  symm
  refine sum_bij (fun z _ => ((z.1,p.1),(z.2,p.2))) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hh,hk⟩ := mem_product.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨hh,hl⟩,mem_product.mpr ⟨hk,hl'⟩⟩,hr,he⟩,rfl⟩
  · intro z _ w _ e
    exact congrArg (fun b : (ℕ × ℕ) × (ℕ × ℕ) => (b.1.1,b.2.1)) e
  · rintro ⟨⟨k,l⟩,h,l'⟩ hz0
    obtain ⟨hz,hp⟩ := mem_filter.mp hz0
    change (l,l') = p at hp
    subst p
    obtain ⟨hz',_,he⟩ := mem_filter.mp hz
    obtain ⟨hk,hh⟩ := mem_product.mp hz'
    exact ⟨(k,h),mem_filter.mpr ⟨mem_product.mpr
      ⟨(mem_product.mp hk).1,(mem_product.mp hh).1⟩,he⟩,rfl⟩
  · intros
    rfl

private lemma diff_mem {U H : ℕ} (a : ℤ) {p z : ℕ × ℕ} (hp : p ∈ denoms U)
    (hz : z ∈ Icc 1 H ×ˢ Icc 1 H) : diff a p z ∈ insert 0 (ns a U H) := by
  by_cases he : diff a p z = 0
  · exact mem_insert.mpr (.inl he)
  refine mem_insert.mpr (.inr (mem_erase.mpr ⟨he, mem_Icc.mpr (abs_le.mp ?_)⟩))
  have bound {k l : ℕ} (hk : k ∈ Icc 1 H) (hl : l ∈ Ioc (U/2) U) :
      (k:ℤ) * l ≤ (U:ℤ) * H := by
    rw [mul_comm]
    exact_mod_cast Nat.mul_le_mul (mem_Ioc.mp hl).2 (mem_Icc.mp hk).2
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨hk,hh⟩ := mem_product.mp hz
  rw [diff, abs_mul, Nat.cast_mul, Nat.cast_mul, mul_assoc, Int.natCast_natAbs]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨by linarith [bound hh hx,show (0:ℤ) ≤ (z.1:ℤ)*p.2 by positivity],
     by linarith [bound hk hy,show (0:ℤ) ≤ (z.2:ℤ)*p.1 by positivity]⟩) (abs_nonneg _)

private lemma pairTrig_eq {U : ℕ} (a : ℤ) (H : ℕ) {p : ℕ × ℕ}
    (hp : p ∈ denoms U) (α : ℕ → ℕ → ℂ) :
    pairTrig a H p.1 p.2 α = trig (insert 0 (ns a U H)) (pairCoeff a H p α) := by
  funext x
  let A := fun z : ℕ × ℕ =>
    α z.1 p.1 * conj (α z.2 p.2) * expo (-(diff a p z:ℝ) * x)
  have hm : ∀ z ∈ Icc 1 H ×ˢ Icc 1 H, diff a p z ∈ insert 0 (ns a U H) :=
    fun _ hz => diff_mem a hp hz
  calc
    _ = ∑ z ∈ Icc 1 H ×ˢ Icc 1 H, A z := by rw [sum_product]; rfl
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to hm, trig]
      refine sum_congr rfl fun n _ => ?_
      rw [pairCoeff, sum_mul]
      refine sum_congr rfl fun z hz => ?_
      dsimp only [A]
      rw [(mem_filter.mp hz).2]

lemma row_seed (a : ℤ) (U H r : ℕ) (α : ℕ → ℕ → ℂ) (T : ℝ) (w : Point) :
    seed T (trig (insert 0 (ns a U H)) (cSum a U H α r)) β₀ w =
      ∑ p ∈ divisors U r, seed T (pairTrig a H p.1 p.2 α) β₀ w := by
  by_cases hw : 0 ≤ w.2.2 ∧ w.2.2 < 1
  · simp only [seed, ite_eq_left hw, ← sum_mul]
    congr 1
    simp only [trig, cSum_split, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [pairTrig_eq a H (mem_filter.mp hp).1]
    rfl
  · simp [seed, hw]

lemma pair_chart {U H : ℕ} (a : ℤ) {p : ℕ × ℕ} (hp : p ∈ denoms U)
    (α : ℕ → ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    ChartTest (seed T (pairTrig a H p.1 p.2 α) β₀) := by
  rw [pairTrig_eq a H hp]
  exact chartTest_seed hT β₀_good (trig_continuous _ _).measurable ⟨_,trig_bound _ _⟩

lemma pair_diagonal {U H : ℕ} {a : ℤ} (ha : a ≠ 0) {p : ℕ × ℕ}
    (hp : p ∈ denoms U) (hH : H ≤ U) {α : ℕ → ℕ → ℂ} (hα : ∀ k l, ‖α k l‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) :
    (∫ w, ‖seed T (pairTrig a H p.1 p.2 α) β₀ w‖^2 ∂μ) ≤
      128000 * T * (2 * (p.1.gcd p.2 : ℝ) * (H:ℝ)^2) := by
  rw [pairTrig_eq a H hp]
  refine (seed_L2 hT β₀_good (trig_continuous _ _).measurable ⟨_,trig_bound _ _⟩).trans ?_
  rw [trig_parseval]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (show (∑ n ∈ insert 0 (ns a U H), ((hits a H p n).card:ℝ)^2)
      ≤ 2 * (p.1.gcd p.2:ℝ) * (H:ℝ)^2 by exact_mod_cast sum_hits_sq ha hp hH _)
  refine sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  unfold pairCoeff
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ hits a H p n, (1 : ℝ) := by
      refine sum_le_sum fun z _ => ?_
      rw [norm_mul, RCLike.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hα _ _)).trans (hα _ _)
    _ = _ := by simp

lemma sum_dot_le {ι : Type} (r : ℕ) {s : Finset ι} {F : Point → ℂ}
    {G : ι → Point → ℂ} (hF : ChartTest F) (hG : ∀ i ∈ s, ChartTest (G i))
    (hs : ∀ w, F w = ∑ i ∈ s, G i w) :
    (dot r F F).re ≤ s.card * ∑ i ∈ s, (dot r (G i) (G i)).re := by
  have he : dot r F F = ∑ i ∈ s, dot r (G i) F := by
    unfold dot
    rw [← integral_finsetSum _ (fun i hi => integrable_dot r (hG i hi) hF)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun w => by simp only [hs w, sum_mul]
  have hu : (dot r F F).re ≤ ∑ i ∈ s, ‖dot r (G i) F‖ :=
    (Complex.re_le_norm _).trans (by rw [he]; exact norm_sum_le _ _)
  by_cases hp : 0 < (dot r F F).re
  · apply (mul_le_mul_iff_left₀ hp).mp
    rw [← sq]
    refine (pow_le_pow_left₀ hp.le hu 2).trans ?_
    calc
      _ ≤ (s.card:ℝ) * ∑ i ∈ s, ‖dot r (G i) F‖^2 := by
        simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖dot r (G i) F‖)
      _ ≤ (s.card:ℝ) * ∑ i ∈ s, (dot r (G i) (G i)).re * (dot r F F).re := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun i hi =>
          norm_dot_sq_le r (hG i hi) hF) (by positivity)
      _ = _ := by rw [← sum_mul, mul_assoc]
  · exact (le_of_not_gt hp).trans
      (mul_nonneg (by positivity) (sum_nonneg fun i hi => dot_nonneg r (hG i hi)))

end GBLin.SplitGeo

end

end

/- SplitGeoOrbit -/
section

/-! The two translated horizontal tests from the same ordered pair of
denominators separate into two complete unit sums. The normalization and
unfolding use the Fouvry-Iwaniec average theorem, GeomSelfExact and GeomKernel. -/

noncomputable section
namespace GBLin.SplitGeo
open Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom Finset MeasureTheory
open scoped ComplexConjugate

theorem pairTrig_continuous (a : ℤ) (H l l' : ℕ) (α : ℕ → ℕ → ℂ) :
    Continuous (pairTrig a H l l' α) := by
  unfold pairTrig expo
  fun_prop

theorem pairTrig_periodic (a : ℤ) (H l l' : ℕ) (α : ℕ → ℕ → ℂ) :
    Function.Periodic (pairTrig a H l l' α) 1 := by
  intro x
  simp only [pairTrig, mul_add, mul_one, expo_add, ← Int.cast_neg, expo_integer, mul_one]

theorem pairTrig_bdd (a : ℤ) (H l l' : ℕ) (α : ℕ → ℕ → ℂ) :
    ∃ K : ℝ, ∀ x, ‖pairTrig a H l l' α x‖ ≤ K := by
  refine ⟨∑ k ∈ Icc 1 H, ∑ h ∈ Icc 1 H, ‖α k l * conj (α h l')‖, fun x => ?_⟩
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => (norm_sum_le _ _).trans_eq ?_)
  simp only [norm_mul, norm_expo, mul_one]

private def strip (a : ℤ) (H l l' : ℕ) (α : ℕ → ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ Icc 1 H, α k l * expo (-(a : ℝ) * k * l' * x)

private theorem pair_sep (a : ℤ) (H l l' : ℕ) (α : ℕ → ℕ → ℂ) (x : ℝ) :
    pairTrig a H l l' α x = strip a H l l' α x * conj (strip a H l' l α x) := by
  simp only [strip, pairTrig, map_sum, map_mul, sum_mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun h _ => ?_
  have hn : -(freq a (k,l) (h,l') : ℝ) * x =
      -(a : ℝ) * k * l' * x - (-(a : ℝ) * h * l * x) := by
    simp only [freq, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    ring
  rw [hn, expo_sub]
  ring

private def shiftedWt (a : ℤ) (l l' : ℕ) (α : ℕ → ℕ → ℂ) (u v : ℝ) (k h : ℕ) : ℂ :=
  α k l * conj (α h l) * expo (-(a : ℝ)*k*l'*u - (-(a : ℝ)*h*l'*v))

private theorem shiftedWt_le (a : ℤ) (l l' : ℕ) {α : ℕ → ℕ → ℂ}
    (hα : ∀ k l, ‖α k l‖ ≤ 1) (u v : ℝ) (k h : ℕ) :
    ‖shiftedWt a l l' α u v k h‖ ≤ 1 := by
  rw [shiftedWt, norm_mul, norm_expo, mul_one, norm_mul, RCLike.norm_conj]
  exact (mul_le_mul (hα k l) (hα h l) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem strip_slot {a b c : ℤ} {H j l l' : ℕ} (α : ℕ → ℕ → ℂ) (u v : ℝ)
    (hc : (a : ℝ) * l' / c = (b : ℝ) / (j * (l : ℝ))) (d : ℕ) (i : ℤ) :
    strip a H l l' α (-(d : ℝ) / c + u) * conj (strip a H l l' α ((i : ℝ) / c + v)) =
      slot b H j l (shiftedWt a l l' α u v) d i := by
  simp only [strip, slot, shiftedWt, map_sum, map_mul, sum_mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun h _ => ?_
  have hn : -(a : ℝ) * k * l' * (-(d : ℝ) / c + u) -
      (-(a : ℝ) * h * l' * ((i : ℝ) / c + v)) =
      (-(a : ℝ)*k*l'*u - (-(a : ℝ)*h*l'*v)) +
       (b : ℝ) * ((k : ℝ) * d + (h : ℝ) * i) / (j * (l : ℝ)) := by
    rw [show (b : ℝ) * ((k : ℝ) * d + (h : ℝ) * i) / (j * (l : ℝ)) =
        ((b : ℝ) / (j * (l : ℝ))) * ((k : ℝ) * d + (h : ℝ) * i) by ring, ← hc]
    ring
  rw [mul_mul_mul_comm, ← expo_sub, hn, expo_add, ← mul_assoc]

private theorem horiz_le {a b c : ℤ} {H j l l' : ℕ} {R : ℕ → ℕ → ℕ → ℝ}
    (hj : 0 < j) (hl : 0 < l) (hl' : 0 < l') (hR : Majorizes a H R)
    {α : ℕ → ℕ → ℂ} (hα : ∀ k l, ‖α k l‖ ≤ 1)
    (hc : c.natAbs = j*l*l') (hb : b.natAbs = a.natAbs)
    (h1 : (a : ℝ) * l' / c = (b : ℝ) / (j * (l : ℝ)))
    (h2 : (a : ℝ) * l / c = (b : ℝ) / (j * (l' : ℝ))) (u v : ℝ) :
    ‖∑ d ∈ units c.natAbs,
        pairTrig a H l l' α (-(d : ℝ) / c + u) *
          conj (pairTrig a H l l' α ((d.gcdA c.natAbs : ℝ) / c + v))‖ ≤ R j l l' := by
  refine le_trans (le_of_eq (congrArg norm ?_))
    (hR.2 hb hj hl hl' _ _ (shiftedWt_le a l l' hα u v) (shiftedWt_le a l' l hα u v))
  rw [hc, complete]
  refine sum_congr rfl fun d _ => ?_
  rw [pair_sep, pair_sep, ← strip_slot α u v h1, ← strip_slot α u v h2]
  simp only [map_mul, starRingEnd_self_apply]
  ring


private theorem block_contribution {a c : ℤ} {H j l l' : ℕ} {R : ℕ → ℕ → ℕ → ℝ}
    (hj : 0 < j) (hl : 0 < l) (hl' : 0 < l') (hR : Majorizes a H R)
    {α : ℕ → ℕ → ℂ} (hα : ∀ k l, ‖α k l‖ ≤ 1)
    (hc : c.natAbs = j*l*l') (T : ℝ) :
    ‖plainBlock T T T β₀ β₀ (pairTrig a H l l' α) (pairTrig a H l l' α) c‖ ≤
      200000 * R j l l' := by
  have hx : |(c : ℝ)| = (j : ℝ) * l * l' := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, hc]
    push_cast
    rfl
  obtain ⟨b, hb, h1, h2⟩ : ∃ b : ℤ, b.natAbs = a.natAbs ∧
      (a : ℝ) * l' / c = (b : ℝ) / (j * (l : ℝ)) ∧
      (a : ℝ) * l / c = (b : ℝ) / (j * (l' : ℝ)) := by
    rcases le_total 0 (c : ℝ) with hn|hn
    · rw [abs_of_nonneg hn] at hx
      exact ⟨a, rfl, by rw [hx]; field_simp, by rw [hx]; field_simp⟩
    · rw [abs_of_nonpos hn, neg_eq_iff_eq_neg] at hx
      exact ⟨-a, Int.natAbs_neg _, by rw [hx, Int.cast_neg]; field_simp,
        by rw [hx, Int.cast_neg]; field_simp⟩
  have hm := (pairTrig_continuous a H l l' α).measurable
  obtain ⟨K, hK⟩ := pairTrig_bdd a H l l' α
  have hh := norm_mixed_sum_sub_le β₀_good β₀_good (units c.natAbs) hm hm
    ⟨K, fun x => ⟨hK x, hK x⟩⟩ ((c : ℝ) / T) (plainX T T c) (plainY T T c)
    (by intro; unfold Function.uncurry plainX; fun_prop)
    (by intro; unfold Function.uncurry plainY; fun_prop) 0 (hR.1 j l l')
    (by
      intro u v _ _ _ _
      rw [sub_zero]
      unfold plainX plainY
      simp only [sub_eq_add_neg]
      exact horiz_le hj hl hl' hR hα hc hb h1 h2 _ _)
  rwa [zero_mul, sub_zero] at hh

private theorem signed_pairs {r : ℕ} (hr : 0 < r) {B : ℝ} (hB : 0 ≤ B)
    (F : ℤ → ℂ) (W : ℕ → ℝ) (hW : ∀ j, 0 ≤ W j)
    (hF : ∀ (c : ℤ) (j : ℕ), 0 < j → c.natAbs = j*r → ‖F c‖ ≤ 200000 * W j) :
    ‖∑ c ∈ Geom.mods (r*B) r, ((((r:ℝ)*B / |(c:ℝ)|):ℝ):ℂ) * F c‖ ≤
      10^9 * B * ∑ j ∈ Icc 1 ⌊200000*B⌋₊, W j / j := by
  let S := Geom.mods (r*B) r
  let f := fun c : ℤ => c.natAbs / r
  have hmul (c : ℤ) (hc : c ∈ S) : f c * r = c.natAbs := by
    exact Nat.div_mul_cancel (by simpa using Int.natAbs_dvd_natAbs.mpr (mem_filter.mp hc).2.2)
  have hmap (c : ℤ) (hc : c ∈ S) : f c ∈ Icc 1 ⌊200000*B⌋₊ := by
    obtain ⟨hI, hc0, _⟩ := mem_filter.mp hc
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hI
    apply mem_Icc.mpr
    constructor
    · exact Nat.pos_of_ne_zero (fun he => by
        have ht := hmul c hc
        rw [he, zero_mul] at ht
        exact hc0 (Int.natAbs_eq_zero.mp ht.symm))
    · have ha : c.natAbs ≤ ⌊200000 * ((r:ℝ)*B)⌋₊ := by omega
      apply Nat.le_floor
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < r by positivity)
      rw [← Nat.cast_mul, hmul c hc]
      exact (Nat.floor_le (show (0:ℝ) ≤ 200000 * ((r:ℝ)*B) by positivity) |>.trans_eq
        (show 200000 * ((r:ℝ)*B) = 200000 * B * r by ring)) |>.trans'
          (Nat.cast_le.mpr ha)
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_fiberwise_of_maps_to hmap, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj0 : 0 < j := (mem_Icc.mp hj).1
  let A := S.filter (fun c => f c = j)
  have he (c : ℤ) (hc : c ∈ A) : c.natAbs = j*r := by
    obtain ⟨hc',ht⟩ := mem_filter.mp hc
    rw [← ht, hmul c hc']
  have hn : A.card ≤ 2 := by
    refine (card_le_card (t := ({↑(j*r), -↑(j*r)} : Finset ℤ)) ?_).trans card_le_two
    intro c hc
    simp only [mem_insert, mem_singleton, ← he c hc]
    exact Int.natAbs_eq c
  calc
    _ ≤ ∑ _c ∈ A, B / (j : ℝ) * (200000 * W j) := by
        refine sum_le_sum fun c hc => ?_
        have hx : |(c : ℝ)| = (j : ℝ)*r := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, he c hc, Nat.cast_mul]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hx,
          show (r:ℝ)*B / ((j:ℝ)*r) = B / j by field_simp, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hF c j hj0 (he c hc)) (by positivity)
    _ ≤ (2:ℝ) * (B / (j : ℝ) * (200000 * W j)) := by
        rw [sum_const, nsmul_eq_mul]
        have := hW j
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    _ = 400000 * (B * (W j / j)) := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      have := hW j
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- Unfold a single ordered pair. The zero entry stays as its exact diagonal
mass, while each nonzero level contributes two signs and the factor B / j. -/
theorem pair_orbit {a : ℤ} {H l l' : ℕ} {B : ℝ} {R : ℕ → ℕ → ℕ → ℝ}
    (hl : 0 < l) (hl' : 0 < l') (hB : 1 ≤ B) (hR : Majorizes a H R)
    (α : ℕ → ℕ → ℂ) (hα : ∀ k l, ‖α k l‖ ≤ 1) :
    let T := ((l*l' : ℕ) : ℝ)*B
    let F := seed T (pairTrig a H l l' α) β₀
    (dot (l*l') F F).re ≤ (∫ w, ‖F w‖^2 ∂μ) +
      10^9 * B * ∑ j ∈ Icc 1 ⌊200000*B⌋₊, R j l l' / j := by
  intro T F
  have hB0 : 0 < B := by linarith
  have hT : 0 < T := by unfold T; positivity
  have hm := (pairTrig_continuous a H l l' α).measurable
  have hp := pairTrig_periodic a H l l' α
  obtain ⟨K, hK⟩ := pairTrig_bdd a H l l' α
  have hf : ChartTest F := chartTest_seed hT β₀_good hm ⟨K,hK⟩
  rw [dot_eq_tsum _ hf hf]
  unfold F
  rw [plain_tsum _ hT hT (Real.mul_self_sqrt hT.le).symm β₀_good β₀_good hm hm
    ⟨K, fun x => ⟨hK x,hK x⟩⟩ hp hp
    (summable_of_hasFiniteSupport (dot_integral_finite _ hf hf)), Complex.add_re]
  refine add_le_add (le_of_eq ?_) ((Complex.re_le_norm _).trans ?_)
  · simp only [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_re]
  · exact signed_pairs (Nat.mul_pos hl hl') hB0.le _ (fun j => R j l l')
      (fun j => hR.1 j l l') (fun c j hj hc =>
        block_contribution hj hl hl' hR hα (by rw [hc,mul_assoc]) T)

end GBLin.SplitGeo

end

end

/- SplitGeoRows -/
section

/-! First-cusp energy. Cauchy over the factorizations of a row costs one
divisor function. We sum the diagonal by the gcd bound and the remaining
terms by the supplied arithmetic estimate, retaining the zero mode. -/

noncomputable section
namespace GBLin.SplitGeo
open Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom Finset
open Dwork.Tau.Mean.Geom.Collisions

private def pairCost (U H : ℕ) (B : ℝ) (R : ℕ → ℕ → ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  128000 * ((U:ℝ)^2 * B) * (2 * (p.1.gcd p.2:ℝ) * (H:ℝ)^2) +
    10^9 * B * ∑ j ∈ Icc 1 ⌊200000*B⌋₊, R j p.1 p.2 / j

variable {a : ℤ} {U H r : ℕ} {B D : ℝ} {α : ℕ → ℕ → ℂ} {R : ℕ → ℕ → ℕ → ℝ}

private lemma cost_nonneg (hB : 1 ≤ B) (hR : Majorizes a H R) (p : ℕ × ℕ) :
    0 ≤ pairCost U H B R p := by
  have hb := zero_le_one.trans hB
  unfold pairCost
  exact add_nonneg (by positivity) (mul_nonneg (by positivity) (sum_nonneg fun j _ =>
    div_nonneg (hR.1 j p.1 p.2) (by positivity)))

private lemma one_pair (ha : a ≠ 0) (hH : H ≤ U) (hB : 1 ≤ B) (hR : Majorizes a H R)
    (hα : ∀ k l, ‖α k l‖ ≤ 1) (hr : r ∈ rows U) {p : ℕ × ℕ}
    (hp : p ∈ divisors U r) :
    let G := seed (r * B) (pairTrig a H p.1 p.2 α) β₀
    (dot r G G).re ≤ pairCost U H B R p := by
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨hr₀,hrU⟩ := mem_Icc.mp (mem_filter.mp hr).1
  have hl := left_pos hp
  have hl' := Nat.zero_lt_of_lt (mem_Ioc.mp (mem_product.mp hp).2).1
  have hb : 0 < B := zero_lt_one.trans_le hB
  have ht : 0 < (r:ℝ)*B := by positivity
  have hr' : (r:ℝ) ≤ (U:ℝ)^2 := by exact_mod_cast hrU
  have h := pair_orbit hl hl' hB hR α hα
  rw [he] at h
  refine h.trans (add_le_add_left ?_ _)
  refine (pair_diagonal ha hp hH hα ht).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr' hb.le) (by positivity))
    (by positivity)

private lemma one_row (ha : a ≠ 0) (hH : H ≤ U) (hB : 1 ≤ B) (hR : Majorizes a H R)
    (hα : ∀ k l, ‖α k l‖ ≤ 1) (hr : r ∈ rows U)
    (hd : (r.divisors.card:ℝ) ≤ D) :
    let F := seed (r * B) (trig (insert 0 (ns a U H)) (cSum a U H α r)) β₀
    (dot r F F).re ≤ D * ∑ p ∈ divisors U r, pairCost U H B R p := by
  intro F
  let G := fun p : ℕ × ℕ => seed (r * B) (pairTrig a H p.1 p.2 α) β₀
  have hr₀ := (mem_Icc.mp (mem_filter.mp hr).1).1
  have hb : 0 < B := zero_lt_one.trans_le hB
  have ht : 0 < (r:ℝ)*B := by positivity
  have hF : ChartTest F :=
    chartTest_seed ht β₀_good (trig_continuous _ _).measurable ⟨_,trig_bound _ _⟩
  have hG : ∀ p ∈ divisors U r, ChartTest (G p) :=
    fun _ hp => pair_chart a (mem_filter.mp hp).1 α ht
  have hc : ((divisors U r).card : ℝ) ≤ D :=
    (Nat.cast_le.mpr (card_divisors hr)).trans hd
  exact (sum_dot_le r hF hG (row_seed a U H r α _)).trans
    (mul_le_mul hc (sum_le_sum fun p hp => one_pair ha hH hB hR hα hr hp)
      (sum_nonneg (fun p hp => dot_nonneg r (hG p hp)))
      (le_trans (by positivity) hd))

private lemma total_cost {Z : ℝ} (hD : 0 ≤ D)
    (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ U^2 → (n.divisors.card : ℝ) ≤ D)
    (hB : 1 ≤ B) (hZ : (∑ p ∈ denoms U, ∑ j ∈ Icc 1 ⌊200000*B⌋₊, R j p.1 p.2 / j)
      ≤ Z * (U:ℝ)^4 * (H:ℝ)^2) :
    (∑ p ∈ denoms U, pairCost U H B R p) ≤
      (256000*D + 10^9*Z) * B * (U:ℝ)^4 * (H:ℝ)^2 := by
  have hb := zero_le_one.trans hB
  unfold pairCost
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, ← mul_sum]
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_gcd hD hdiv)
        (by positivity)) (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left hZ (by positivity))) ?_
  exact le_of_eq (by ring)

theorem first_energy_of_arithmetic (har : arithmeticBound) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X U H : ℕ} {B : ℝ} {a : ℤ},
    3 ≤ X → U ≤ X → 1 ≤ H → H^2 ≤ U → 1 ≤ B → B * H ≤ U →
    a ≠ 0 → a.natAbs ≤ X →
    ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) →
    (∑ r ∈ rows U, (dot r
      (seed (r * B) (trig (insert 0 (ns a U H)) (cSum a U H α r)) β₀)
      (seed (r * B) (trig (insert 0 (ns a U H)) (cSum a U H α r)) β₀)).re)
      ≤ C * (X : ℝ)^ε * B * (U : ℝ)^4 * (H : ℝ)^2 := by
  obtain ⟨C,hC,hc⟩ := har (ε/2) (by positivity)
  obtain ⟨M,hM,hτ⟩ := InverseCompletion.farey_divisors_card_le_rpow (ε / 4) (by positivity)
  refine ⟨M * (256000*M + 10^9*C),by positivity,?_⟩
  intro X U H B a hX hUX hH hHU hB hBH ha haX α hα
  obtain ⟨R,hR,hr⟩ := hc hX hUX hH hHU hB hBH ha haX
  have hh : H ≤ U := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans hHU
  let D := M * (X:ℝ)^(ε/2)
  have hD : 0 ≤ D := by unfold D; positivity
  have hdiv (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ U ^ 2) : (n.divisors.card : ℝ) ≤ D := by
    refine (hτ n hn).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hm : (n : ℝ) ≤ (X : ℝ) ^ 2 := by
      exact_mod_cast hn'.trans (Nat.pow_le_pow_left hUX 2)
    refine (Real.rpow_le_rpow (by positivity) hm (by positivity : 0 ≤ ε / 4)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    congr 1
    push_cast
    ring
  have hd (r : ℕ) (hr : r ∈ rows U) : (r.divisors.card:ℝ) ≤ D :=
    (mem_Icc.mp (mem_filter.mp hr).1).elim (hdiv r)
  refine (sum_le_sum fun r h => one_row ha hh hB hR hα h (hd r h)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left
    ((sum_divisors U _ (cost_nonneg hB hR)).trans (total_cost hD hdiv hB hr)) hD).trans_eq ?_
  unfold D
  have he : (X:ℝ)^ε = ((X:ℝ)^(ε/2))^2 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    ring
  rw [he]
  ring

end GBLin.SplitGeo

end

end

/- SplitGeoFinal -/
section

/-! The first energy for an arbitrary shift. The divisor loss in the individual
complete-sum bound is kept local until both denominator indices are restricted. -/

noncomputable section
namespace GBLin.SplitGeo
open Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom Finset

private theorem product_le {x y D E X Y Z : ℝ}
    (hd : 0 ≤ D) (he : 0 ≤ E) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hx : x^2 ≤ D^3 * X * Z) (hy : y^2 ≤ E^3 * Y * Z) :
    x * y ≤ max D E ^ 3 * Real.sqrt X * Real.sqrt Y * Z := by
  let W := max D E
  have h' : 0 ≤ W := le_trans hd (le_max_left _ _)
  have hx' : x^2 ≤ W^3 * X * Z := hx.trans (by unfold W; gcongr; exact le_max_left _ _)
  have hy' : y^2 ≤ W^3 * Y * Z := hy.trans (by unfold W; gcongr; exact le_max_right _ _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine (mul_le_mul hx' hy' (sq_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hX, Real.sq_sqrt hY]
  unfold W
  ring

def divisorMax (j l l' : ℕ) : ℝ :=
  let g := l.gcd l'
  let M := j*g
  max ((rest M (l/g)).divisors.card:ℝ) ((rest M (l'/g)).divisors.card:ℝ)

def residueCost (A H j l l' : ℕ) : ℝ :=
  divisorMax j l l' ^ 3 * charge A H j l l'

theorem majorizes_cost (a : ℤ) (H : ℕ) : Majorizes a H (residueCost a.natAbs H) := by
  constructor
  · intro j l l'
    exact mul_nonneg (pow_nonneg (by unfold divisorMax; dsimp only; positivity) 3)
      (charge_nonneg _ _ _ _ _)
  intro b hb j l l' hj hl hl' w w' hw hw'
  rw [← hb]
  let g := l.gcd l'
  let M := j*g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hl
  have hM : 0 < M := Nat.mul_pos hj hg
  have hu : 0 < l/g := Nat.div_pos (Nat.le_of_dvd hl (Nat.gcd_dvd_left _ _)) hg
  have hv : 0 < l'/g := Nat.div_pos (Nat.le_of_dvd hl' (Nat.gcd_dvd_right _ _)) hg
  have hprod := product_le (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (liftNorm_sq hM hu b H w hw) (liftNorm_sq hM hv b H w' hw')
  refine (norm_complete_le b H hj hl hl' w w').trans ?_
  refine (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg g)).trans_eq ?_
  dsimp only [residueCost, divisorMax, charge, M, g]
  ring

private theorem divisorMax_le {X U j : ℕ} {D : ℝ} (hU : U ≤ X) (hj : 0 < j)
    (hD : ∀ n : ℕ, 0 < n → n ≤ X → (n.divisors.card:ℝ) ≤ D)
    {p : ℕ × ℕ} (hp : p ∈ Collisions.denoms U) :
    divisorMax j p.1 p.2 ≤ D := by
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨hx,hx'⟩ := mem_Ioc.mp hx
  obtain ⟨hy,hy'⟩ := mem_Ioc.mp hy
  let g := p.1.gcd p.2
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega : 0 < p.1)
  have hr (l : ℕ) (hl : 0 < l) (hl' : l ≤ U) (hlg : g ∣ l) :
      ((rest (j*g) (l/g)).divisors.card:ℝ) ≤ D := by
    have hu := Nat.div_pos (Nat.le_of_dvd hl hlg) hg
    have he := (part_rest (Nat.mul_pos hj hg) hu).1
    exact hD _ (Nat.pos_of_mul_pos_left (he.symm ▸ hu))
      ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans (hl'.trans hU)))
  exact max_le (hr _ (by omega) hx' (Nat.gcd_dvd_left _ _))
    (hr _ (by omega) hy' (Nat.gcd_dvd_right _ _))

theorem arithmetic : arithmeticBound := by
  intro ε he
  obtain ⟨C, hC, hcharge⟩ := charge_sum (ε/2) (by positivity)
  obtain ⟨D, hD, hdiv⟩ := InverseCompletion.farey_divisors_card_le_rpow (ε/6) (by positivity)
  refine ⟨D^3*C, by positivity, ?_⟩
  intro X U H B a hX hU hH hHU hB hBH ha haX
  refine ⟨residueCost a.natAbs H, majorizes_cost a H, ?_⟩
  have hc := hcharge hX hU hH hHU hB hBH (Int.natAbs_pos.mpr ha) haX
  let W := D * (X:ℝ)^(ε/6)
  have hW : 0 ≤ W := by unfold W; positivity
  have hd (n : ℕ) (hn : 0 < n) (hn' : n ≤ X) : (n.divisors.card:ℝ) ≤ W := by
    refine (hdiv n hn).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn') (by positivity)
  calc
    _ ≤ W^3 * ∑ p ∈ Collisions.denoms U, ∑ j ∈ Icc 1 ⌊200000*B⌋₊,
        charge a.natAbs H j p.1 p.2 / j := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [residueCost, ← mul_div_assoc]
      have h₁ := divisorMax_le hU (mem_Icc.mp hj).1 hd hp
      have h₂ : 0 ≤ divisorMax j p.1 p.2 := by unfold divisorMax; dsimp only; positivity
      have h₃ := charge_nonneg a.natAbs H j p.1 p.2
      gcongr
    _ ≤ W^3 * (C * (X:ℝ)^(ε/2) * (U:ℝ)^4 * (H:ℝ)^2) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by
      have hx : 0 < (X:ℝ) := by positivity
      have hp : ((X:ℝ)^(ε/6))^3 * (X:ℝ)^(ε/2) = (X:ℝ)^ε := by
        rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
        congr 1
        push_cast
        ring
      unfold W
      rw [← hp]
      ring

theorem first_energy (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X U H : ℕ} {B : ℝ} {a : ℤ},
    3 ≤ X → U ≤ X → 1 ≤ H → H^2 ≤ U → 1 ≤ B → B * H ≤ U →
    a ≠ 0 → a.natAbs ≤ X →
    ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) →
    (∑ r ∈ rows U, (dot r
      (seed (r * B) (trig (insert 0 (ns a U H)) (cSum a U H α r)) β₀)
      (seed (r * B) (trig (insert 0 (ns a U H)) (cSum a U H α r)) β₀)).re)
      ≤ C * (X : ℝ)^ε * B * (U : ℝ)^4 * (H : ℝ)^2 :=
  first_energy_of_arithmetic arithmetic ε hε

end GBLin.SplitGeo

end

end
