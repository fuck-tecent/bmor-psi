import Conjectures.Goldbach.Hx1454MeanSquare.Part002
import Conjectures.Goldbach.Hx1454MeanSquare.Part003
import Conjectures.Goldbach.Hx1454MeanSquare.Part026
import Conjectures.Goldbach.Hx1454MeanSquare.Part027
import Conjectures.Goldbach.Hx1454MeanSquare.Part030
import Conjectures.Goldbach.Hx1454MeanSquare.Part031
import Mathlib

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.TrimJoinUniform -/
section
namespace HXMS19.TrimJoin

open EndpointPowers Sample Finset Boxes ArcChoice

set_option maxRecDepth 16384 in

theorem uniform {p : Params} {Q V P δ : ℝ} {X S K : ℕ} {J : Finset ℕ}
    {ψ : ℝ → ℝ} {t : AddCircle (1:ℝ)}
    (h : FiniteScales p Q S J.card (normalized X δ V) P)
    (hx : 0 < X) (hb : Block ψ X δ t J V P) (hc : Critical X δ t J V P)
    (hQ : Q = Real.sqrt (4*(X:ℝ))) (hK : K = ⌈1024*(4*(X:ℝ)/S)⌉₊) :
    ∀ I ⊆ table J S, energy I (bin X K t) K ≤
      42*(P*S/Q)*I.card + 46*(S:ℝ)*J.card*(Q^(2*p.v)/2) ∧
      tagEnergy I (bin X K t) K S ≤ 1024*(S:ℝ)*J.card := by
  have hX : Q^2 = 4*(X:ℝ) := by rw [hQ, Real.sq_sqrt (by positivity)]
  obtain ⟨hn, hB, hk, _, _, hY⟩ :=
    TablePower.grid_inputs p h.base h.gap hX h.width h.count hK
  have hP := TablePower.four_mul_S_sq_lt_P p h.base h.gap h.width h.lower
  have hS : 20 < S := by
    exact_mod_cast (show (20:ℝ) < 2048 by norm_num).trans_le
      (TablePower.S_lower p h.base h.gap h.width)
  have hv : normalized X δ V = Q^(3-2*p.v) := by
    rw [h.height, show 2+p.g = 3-2*p.v by linarith only [p.scales.2.1]]
  have hτ : 0 < (X:ℝ)^(δ/4) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hx) _
  have hL := (TablePower.folding_scales p (V := V) (zero_lt_one.trans h.base) hτ hv).1
  have h15 := energy_pack_table hx hb hc hP hk hY hS
  rw [← hQ, hL] at h15
  intro I hI
  exact ⟨h15 I hI, tagEnergy_le hI hb.1 hn hB hk hY⟩

end HXMS19.TrimJoin
end

/- Goldbach19.TrimJoinRetained -/
section
namespace HXMS19.TrimJoin

open EndpointPowers Sample Finset Boxes ArcChoice

variable {p : Params} {Q V P δ W : ℝ} {X S K : ℕ} {J : Finset ℕ}
  {ψ : ℝ → ℝ} {t : AddCircle (1:ℝ)}

set_option maxRecDepth 16384 in
theorem retained_of_le (h : FiniteScales p Q S J.card (normalized X δ V) P)
    (hx : 0 < X) (hb : Block ψ X δ t J V P) (hc : Critical X δ t J V P)
    (hQ : Q = Real.sqrt (4*(X:ℝ))) (hK : K = ⌈1024*(4*(X:ℝ)/S)⌉₊)
    (hW : 2^227*(J.card:ℝ)*S^2*Q^(-p.u) ≤ W)
    (hfull : W ≤ energy (table J S) (bin X K t) K) :
    ∃ I, TablePower.Retained J S K (bin X K t) (P*S/Q) W I ∧
      LiftGraph.TwoCells I (bin X K t) := by
  have hX : Q^2 = 4*(X:ℝ) := by rw [hQ, Real.sq_sqrt (by positivity)]
  obtain ⟨_, _, hk, hlarge, _, _⟩ := TablePower.grid_inputs p h.base h.gap hX h.width h.count hK
  have hpos : 0 < K := (Nat.zero_le _).trans_lt hlarge
  have hq := zero_lt_one.trans h.base
  have hp := zero_lt_one.trans_le hb.2.2.1
  have hL : Q^(2*p.v)/2 ≤ Q^(2*p.v) := half_le_self (Real.rpow_pos_of_pos hq _).le
  have hu := uniform h hx hb hc hQ hK
  obtain ⟨I, hi⟩ := TablePower.exists_retained p h.base.le h.width h.count hL
    (by positivity : 0 ≤ P*S/Q) (TablePower.PS_div_Q_le_S p h.base h.width h.upper)
    (fun w _ => cell_lt hpos (Collision.orbitLabel X t w)) hW hfull
    (fun D hD => (hu D hD).1) (hu _ (Subset.refl _)).2
  exact ⟨I, hi, two_cells hx hb hi.sub hk hlarge⟩

set_option maxRecDepth 16384 in
theorem retained (h : FiniteScales p Q S J.card (normalized X δ V) P)
    (hx : 0 < X) (hb : Block ψ X δ t J V P) (hc : Critical X δ t J V P)
    (hQ : Q = Real.sqrt (4*(X:ℝ))) (hK : K = ⌈1024*(4*(X:ℝ)/S)⌉₊)
    (hW : 2^227*(J.card:ℝ)*S^2*Q^(-p.u) ≤ energy (table J S) (bin X K t) K) :
    ∃ I, TablePower.Retained J S K (bin X K t) (P*S/Q)
      (energy (table J S) (bin X K t) K) I ∧ LiftGraph.TwoCells I (bin X K t) :=
  retained_of_le h hx hb hc hQ hK hW le_rfl

end HXMS19.TrimJoin
end

/- Goldbach19.RichLift -/
section
namespace HXMS19.RichLift

noncomputable section

variable {S B Y A α β γ θ φ ψ χ c : ℝ} {p q s t l f : ℕ}

structure Scales (S B Y : ℝ) : Prop where
  one_le : 1 ≤ S
  bandwidth : S ≤ B
  grid : Y = S * B

structure Label (S : ℝ) (p : ℕ) : Prop where
  prime : p.Prime
  lower : S ≤ (p : ℝ)
  upper : (p : ℝ) < 2 * S

lemma Scales.spos (H : Scales S B Y) : 0 < S := zero_lt_one.trans_le H.one_le

lemma Scales.bpos (H : Scales S B Y) : 0 < B := H.spos.trans_le H.bandwidth

lemma Scales.ypos (H : Scales S B Y) : 0 < Y := H.grid.symm ▸ mul_pos H.spos H.bpos

lemma Scales.fourth (H : Scales S B Y) (h : S ^ 5 ≤ Y) : S ^ 4 ≤ B := by
  apply (mul_le_mul_iff_right₀ H.spos).mp
  rw [← H.grid, mul_comm, ← pow_succ]
  exact h

theorem label_product (hS : 0 < S) (hp : Label S p) (hq : Label S q) :
    S ^ 2 ≤ (p : ℝ) * q ∧ (p : ℝ) * q < 4 * S ^ 2 := by
  constructor
  · rw [sq]
    exact mul_le_mul hp.lower hq.lower hS.le (Nat.cast_nonneg _)
  · exact (mul_lt_mul hp.upper hq.upper.le (hS.trans_le hq.lower) (by positivity)).trans_eq
      (by ring)

theorem scale_bounds (H : Scales S B Y) (hp : Label S p) (hq : Label S q) (hne : p ≠ q)
    (hA : A = B * p * q) : Y * S < A ∧ A ≤ 4 * B * S ^ 2 := by
  have hs := H.spos
  have hlo : S * S < (p : ℝ) * q := by
    rcases hp.lower.eq_or_lt with he | hl
    · have hq' : S < (q : ℝ) := hq.lower.lt_of_ne fun h => hne (by exact_mod_cast he.symm.trans h)
      exact mul_lt_mul' hp.lower hq' hs.le (hs.trans_le hp.lower)
    · exact mul_lt_mul hl hq.lower hs (Nat.cast_nonneg _)
  rw [hA, mul_assoc]
  constructor
  · exact lt_of_eq_of_lt (by rw [H.grid]; ring) (mul_lt_mul_of_pos_left hlo H.bpos)
  · exact (mul_le_mul_of_nonneg_left (label_product hs hp hq).2.le H.bpos.le).trans_eq (by ring)

def err (x : ℝ) : ℝ := |x - round x|

lemma err_nonneg (x : ℝ) : 0 ≤ err x := abs_nonneg _

lemma err_sub_le (x y : ℝ) : err (x - y) ≤ err x + err y := by
  refine (round_le (x - y) (round x - round y)).trans ?_
  rw [Int.cast_sub, sub_sub_sub_comm, sub_eq_add_neg]
  exact (abs_add_le _ _).trans_eq (by rw [abs_neg]; rfl)

lemma err_mul_le (n : ℕ) (x : ℝ) : err (n * x) ≤ n * err x := by
  refine (round_le (n * x) ((n : ℤ) * round x)).trans_eq ?_
  rw [Int.cast_mul, Int.cast_natCast, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  rfl

def residue (h : p.Coprime q) (m n : ℤ) : ℕ :=
  (Nat.chineseRemainder h (m % p).toNat (n % q).toNat).val

theorem crt (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) (m n : ℤ) :
    residue h m n < p * q ∧ Int.ModEq p (residue h m n) m ∧
      Int.ModEq q (residue h m n) n := by
  have hr := (Nat.chineseRemainder h (m % p).toNat (n % q).toNat).property
  refine ⟨Nat.chineseRemainder_lt_mul h _ _ hp.ne' hq.ne',
    (Int.natCast_modEq_iff.mpr hr.1).trans ?_, (Int.natCast_modEq_iff.mpr hr.2).trans ?_⟩
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))]
    exact Int.mod_modEq _ _
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq.ne'))]
    exact Int.mod_modEq _ _

def lift (h : p.Coprime q) (θ φ c : ℝ) : ℝ :=
  (c + residue h (round (p * θ - c)) (round (q * φ - c))) / ((p : ℝ) * q)

theorem lift_mem (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q)
    (θ φ : ℝ) (hc : c ∈ Set.Ico (0 : ℝ) 1) : lift h θ φ c ∈ Set.Ico (0 : ℝ) 1 := by
  have hr := (crt hp hq h (round (p * θ - c)) (round (q * φ - c))).1
  have hk : (residue h (round (p * θ - c)) (round (q * φ - c)) : ℝ) + 1 ≤ p * (q : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hr
  unfold lift
  refine ⟨div_nonneg (add_nonneg hc.1 (Nat.cast_nonneg _)) (by positivity), ?_⟩
  rw [div_lt_iff₀ (by positivity : 0 < (p : ℝ) * q)]
  linarith only [hc.2, hk]

structure Projects (Y : ℝ) (p q : ℕ) (θ φ α : ℝ) : Prop where
  left : err (θ - q * α) ≤ 1 / (2 * 1024 * Y)
  right : err (φ - p * α) ≤ 1 / (2 * 1024 * Y)

private lemma project (H : Scales S B Y) (hp : Label S p) (hq : Label S q) {K : ℕ}
    (he : err (p * θ - c) ≤ 1 / (2 * 1024 * B))
    (hr : Int.ModEq p K (round (p * θ - c))) :
    err (θ - q * ((c + K) / ((p : ℝ) * q))) ≤ 1 / (2 * 1024 * Y) := by
  obtain ⟨a, ha⟩ := Int.modEq_iff_add_fac.mp hr
  have ha' : (round (p * θ - c) : ℝ) = K + (p : ℝ) * a := by exact_mod_cast ha
  have hp' := H.spos.trans_le hp.lower
  have hq' := H.spos.trans_le hq.lower
  have hs := H.spos
  have hb := H.bpos
  refine (round_le _ a).trans ?_
  apply (mul_le_mul_iff_right₀ hp').mp
  calc
    _ = err (p * θ - c) := by
      unfold err
      rw [ha', ← abs_of_pos hp', ← abs_mul]
      simp only [abs_of_pos hp']
      congr 1
      field_simp
      ring
    _ ≤ 1 / (2 * 1024 * B) := he
    _ = S * (1 / (2 * 1024 * Y)) := by rw [H.grid]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hp.lower (by have := H.ypos; positivity)

theorem crt_lift (H : Scales S B Y) (hp : Label S p) (hq : Label S q) (h : p.Coprime q)
    (hθ : err (p * θ - c) ≤ 1 / (2 * 1024 * B))
    (hφ : err (q * φ - c) ≤ 1 / (2 * 1024 * B)) :
    Projects Y p q θ φ (lift h θ φ c) := by
  obtain ⟨_, h₁, h₂⟩ := crt hp.prime.pos hq.prime.pos h (round (p * θ - c)) (round (q * φ - c))
  refine ⟨project H hp hq hθ h₁, ?_⟩
  unfold lift
  rw [mul_comm (p : ℝ) (q : ℝ)]
  exact project H hq hp hφ h₂

theorem unscale (H : Scales S B Y) (hp : Label S p) (hq : Label S q) (h : p.Coprime q)
    (h₁ : err (p * θ) ≤ 3 / (1024 * B)) (h₂ : err (q * θ) ≤ 3 / (1024 * B)) :
    err θ ≤ 3 / (1024 * Y) := by
  let m := round (p * θ)
  let n := round (q * θ)
  have hs := H.spos
  have hb := H.bpos
  have hdet : |(((q : ℤ) * m - (p : ℤ) * n : ℤ) : ℝ)| < 1 := by
    calc
      _ = |(p : ℝ) * (q * θ - n) + -((q : ℝ) * (p * θ - m))| := by push_cast; ring_nf
      _ ≤ (p : ℝ) * err (q * θ) + (q : ℝ) * err (p * θ) := by
        apply (abs_add_le _ _).trans_eq
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p),
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)]
        rfl
      _ ≤ 2 * S * (3 / (1024 * B)) + 2 * S * (3 / (1024 * B)) := add_le_add (mul_le_mul hp.upper.le h₂ (err_nonneg _) (by positivity))
          (mul_le_mul hq.upper.le h₁ (err_nonneg _) (by positivity))
      _ < 1 := by field_simp; linarith only [H.bandwidth, hs]
  have hd : |(q : ℤ) * m - (p : ℤ) * n| < 1 := by exact_mod_cast hdet
  have he : (q : ℤ) * m = (p : ℤ) * n := by have := abs_lt.mp hd; omega
  obtain ⟨a, ha⟩ := h.isCoprime.dvd_of_dvd_mul_left (show (p : ℤ) ∣ q * m from ⟨n, he⟩)
  have ha' : (m : ℝ) = (p : ℝ) * a := by exact_mod_cast ha
  apply (mul_le_mul_iff_right₀ hs).mp
  calc
    _ ≤ (p : ℝ) * |θ - a| := mul_le_mul hp.lower (round_le _ _) (err_nonneg _) (by positivity)
    _ = err (p * θ) := by
      change _ = |(p : ℝ) * θ - m|
      rw [ha', ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)]
    _ ≤ 3 / (1024 * B) := h₁
    _ = _ := by rw [H.grid]; field_simp

private lemma projected_contact (H : Scales S B Y) (hs : Label S s) (ht : Label S t)
    (hx : err (θ - p * α) ≤ 1 / (2 * 1024 * Y))
    (hz : err (ψ - p * β) ≤ 1 / (2 * 1024 * Y))
    (he : err (s * θ - t * ψ) ≤ 1 / (1024 * B)) :
    err (p * (s * α - t * β)) ≤ 3 / (1024 * B) := by
  have hS := H.spos
  have hB := H.bpos
  have hY := H.ypos
  rw [show p * (s * α - t * β) =
      (s * θ - t * ψ) - (s * (θ - p * α) - t * (ψ - p * β)) by ring]
  refine (err_sub_le _ _).trans ((add_le_add he ((err_sub_le _ _).trans
    (add_le_add ((err_mul_le _ _).trans (mul_le_mul hs.upper.le hx (err_nonneg _) (by positivity)))
      ((err_mul_le _ _).trans (mul_le_mul ht.upper.le hz (err_nonneg _) (by positivity)))))).trans_eq ?_)
  rw [H.grid]
  field_simp
  ring

def edgeJ (s t : ℕ) (α β : ℝ) : ℤ := round (s * α - t * β)

theorem edge_error (H : Scales S B Y) (hp : Label S p) (hq : Label S q) (h : p.Coprime q)
    (hs : Label S s) (ht : Label S t) (hx : Projects Y p q θ φ α) (hz : Projects Y p q ψ χ β)
    (h₁ : err (s * θ - t * ψ) ≤ 1 / (1024 * B)) (h₂ : err (s * φ - t * χ) ≤ 1 / (1024 * B)) :
    |s * α - t * β - edgeJ s t α β| ≤ 3 / (1024 * Y) :=
  unscale H hp hq h (projected_contact H hs ht hx.right hz.right h₂)
    (projected_contact H hs ht hx.left hz.left h₁)

theorem path_error (H : Scales S B Y) (ht : Label S t) (hl : Label S l) {j k : ℤ}
    (h₁ : |s * α - t * β - j| ≤ 3 / (1024 * Y)) (h₂ : |l * β - f * γ - k| ≤ 3 / (1024 * Y)) :
    |(((s : ℤ) * l : ℤ) : ℝ) * α - (((t : ℤ) * f : ℤ) : ℝ) * γ -
      (((l : ℤ) * j + (t : ℤ) * k : ℤ) : ℝ)| ≤ 12 / (1024 * B) := by
  have hs := H.spos
  have hb := H.bpos
  calc
    _ = |(l : ℝ) * (s * α - t * β - j) + (t : ℝ) * (l * β - f * γ - k)| := by
      push_cast
      ring_nf
    _ ≤ _ := abs_add_le _ _
    _ = (l : ℝ) * |s * α - t * β - j| + (t : ℝ) * |l * β - f * γ - k| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) l),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t)]
    _ ≤ 2 * S * (3 / (1024 * Y)) + 2 * S * (3 / (1024 * Y)) := add_le_add (mul_le_mul hl.upper.le h₁ (abs_nonneg _) (by positivity))
        (mul_le_mul ht.upper.le h₂ (abs_nonneg _) (by positivity))
    _ = _ := by rw [H.grid]; field_simp; ring

theorem two_label_close (H : Scales S B Y) (hp : Label S p) (hq : Label S q) (hne : p ≠ q)
    (h₁ : err (p * θ - p * φ) ≤ 1 / (1024 * B))
    (h₂ : err (q * θ - q * φ) ≤ 1 / (1024 * B)) : err (θ - φ) < 1 / Y := by
  have hb := H.bpos
  have hy := H.ypos
  have hd : 1 / (1024 * B) ≤ 3 / (1024 * B) := by gcongr; norm_num
  rw [← mul_sub] at h₁ h₂
  refine (unscale H hp hq ((Nat.coprime_primes hp.prime hq.prime).mpr hne)
    (h₁.trans hd) (h₂.trans hd)).trans_lt ?_
  field_simp
  norm_num

end

end HXMS19.RichLift
end

/- Goldbach19.ActualScales -/
section
namespace HXMS19.Actual

open EndpointPowers RichLift

variable {p : Params} {Q S N H P B : ℝ}

set_option maxRecDepth 16384 in
theorem folding_density {X : ℕ} {δ V : ℝ}
    (hs : FiniteScales p Q S N (V ^ 2 / (4 * (X : ℝ) ^ (δ / 4))) P)
    (hx : Q ^ 2 = 4 * (X : ℝ)) :
    Q ^ (-p.g) = 4 * (X : ℝ) ^ (δ / 4) * (4 * X) / V ^ 2 := by
  have hq := zero_lt_one.trans hs.base
  calc
    Q ^ (-p.g) = Q ^ (2 : ℝ) / Q ^ (2 + p.g) := by
      rw [← Real.rpow_sub hq, show (2 : ℝ) - (2 + p.g) = -p.g by ring]
    _ = _ := by
      rw [Real.rpow_two, hx, ← hs.height, div_div_eq_mul_div, mul_comm (4 * (X : ℝ))]

set_option maxRecDepth 16384 in
theorem grid_scales (hs : FiniteScales p Q S N H P) {Y : ℝ}
    (hy : Q ^ 2 = Y) (hb : B = Y / S) : Scales S B Y ∧ S ^ 5 ≤ Y := by
  have hs₁ := TablePower.S_lower p hs.base hs.gap hs.width
  have hs₀ : 0 < S := by linarith only [hs₁]
  have hb' : B = Q ^ 2 / S := by rw [hy, hb]
  have hs₂ := TablePower.mul_128_S_le_B p hs.base hs.gap hs.width hb'
  exact ⟨⟨by linarith only [hs₁], by linarith only [hs₀, hs₂],
    by rw [hb, mul_div_cancel₀ _ hs₀.ne']⟩,
    (TablePower.S_fifth_le_Q_sq p hs.base hs.width).trans_eq hy⟩

set_option maxRecDepth 16384 in
theorem transfer {r : Params} (hs : FiniteScales p Q S N H P)
    (hu : r.u = p.u) (hw : r.w = p.w) (hd : r.d = p.d)
    (he : r.e₀ = r.u - r.σ) (hpi : r.π₀ = 0) (hxi : r.ξ = 0) :
    FiniteScales r Q S N H P := by
  refine ⟨hs.base, ?_, ?_, ?_, ?_, hs.upper, ?_, he, hpi, hxi⟩
  · simpa only [Params.a, hd] using hs.width
  · simpa only [Params.ν, hw, hu] using hs.count
  · simpa only [Params.g, hw] using hs.height
  · simpa only [hu] using hs.lower
  · simpa only [Params.gap, hu, hw] using hs.gap

end HXMS19.Actual
end

/- Goldbach19.LiftGraphContact -/
section
namespace HXMS19.LiftGraph

open Finset GraphBounds
open scoped Classical

abbrev ContactPath := GraphBounds.Path (ℕ × ℕ) ℕ

def products (r : ContactPath) : ℤ × ℤ :=
  ((r.s : ℤ) * r.l, (r.t : ℤ) * r.f)

def Supports (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (A : Finset ℕ)
    (out : Row (ℕ × ℕ) ℕ) : Prop :=
  ∀ ⦃x y p q⦄, (y, p, q) ∈ out x → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧
    (x.1, p) ∈ I ∧ (x.2, p) ∈ I ∧ (y.1, q) ∈ I ∧ (y.2, q) ∈ I ∧
      contact g p x = contact g q y

variable {I : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ} {A : Finset ℕ}
  {out : Row (ℕ × ℕ) ℕ} {r r' : ContactPath} {P : Finset ContactPath}

theorem Supports.labels (h : Supports I g A out) (hr : InRow out r) :
    r.s ∈ A ∧ r.t ∈ A ∧ r.l ∈ A ∧ r.f ∈ A :=
  ⟨(h hr.1).1, (h hr.1).2.1, (h hr.2.2.1).1, (h hr.2.2.1).2.1⟩

theorem Supports.primitive (h : Supports I g A out) (ha : ∀ p ∈ A, Nat.Prime p)
    (hr : InRow out r) (hs : Separated r) : IsCoprime (products r).1 (products r).2 := by
  obtain ⟨a, b, c, d⟩ := h.labels hr
  exact PathArithmetic.primitive_of_primes (ha _ a) (ha _ c) (ha _ b) (ha _ d)
    hs.1 hs.2.2.1 hs.2.2.2 hs.2.1

theorem Supports.unique_path (h : Supports I g A out) (ht : TwoCells I g)
    (hr : InRow out r) (hr' : InRow out r') (hsep : Separated r)
    (hx : r.x = r'.x) (hy : r.y = r'.y)
    (hs : r.s = r'.s) (ht' : r.t = r'.t) (hl : r.l = r'.l) (hf : r.f = r'.f) : r = r' := by
  rcases r with ⟨x, z, y, s, t, l, f⟩
  rcases r' with ⟨x', z', y', s', t', l', f'⟩
  dsimp only at hx hy hs ht' hl hf
  subst x' y' s' t' l' f'
  obtain ⟨_, _, _, _, _, hz₁, hz₂, h₁⟩ := h hr.1
  obtain ⟨_, _, _, hw₁, hw₂, _, _, h₂⟩ := h hr.2.2.1
  obtain ⟨_, _, _, _, _, hz₁', hz₂', h₁'⟩ := h hr'.1
  obtain ⟨_, _, _, hw₁', hw₂', _, _, h₂'⟩ := h hr'.2.2.1
  have he := h₁.symm.trans h₁'
  have he' := h₂.trans h₂'.symm
  have hne : t ≠ l := hsep.2.2.2.symm
  have hz : z = z' := Prod.ext
    (ht hne hz₁ hz₁' hw₁ hw₁' (congrArg Prod.fst he) (congrArg Prod.fst he'))
    (ht hne hz₂ hz₂' hw₂ hw₂' (congrArg Prod.snd he) (congrArg Prod.snd he'))
  rw [hz]

private theorem product_label {a b c d : ℕ} (ha : a.Prime) (hc : c.Prime) (hd : d.Prime)
    (h : (a : ℤ) * b = (c : ℤ) * d) : a ∈ ({c, d} : Finset ℕ) := by
  have he : a * b = c * d := by exact_mod_cast h
  have hv : a ∣ c * d := ⟨b, he.symm⟩
  simpa only [mem_insert, mem_singleton, Nat.prime_dvd_prime_iff_eq ha hc,
    Nat.prime_dvd_prime_iff_eq ha hd] using ha.dvd_mul.mp hv

private theorem product_cancel {a b c d : ℕ} (ha : a.Prime) (he : a = c)
    (h : (a : ℤ) * b = (c : ℤ) * d) : b = d := by
  subst c
  exact Nat.eq_of_mul_eq_mul_left ha.pos (by exact_mod_cast h)

theorem Supports.multiplicity (h : Supports I g A out) (ht : TwoCells I g)
    (ha : ∀ p ∈ A, Nat.Prime p) (hr : ∀ r ∈ P, InRow out r)
    (hs : ∀ r ∈ P, Separated r)
    (hx : ∀ r ∈ P, ∀ r' ∈ P, r.x = r'.x) (hy : ∀ r ∈ P, ∀ r' ∈ P, r.y = r'.y)
    (u : ℤ × ℤ) (hu : u ∈ P.image products) :
    (P.filter fun r => products r = u).card ≤ 4 := by
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hu
  obtain ⟨a, b, c, d⟩ := h.labels (hr q hq)
  let T := ({q.s, q.l} : Finset ℕ) ×ˢ ({q.t, q.f} : Finset ℕ)
  have hT : T.card ≤ 4 := by
    rw [show T = _ from rfl, card_product]
    exact Nat.mul_le_mul card_le_two card_le_two
  refine le_trans ?_ hT
  apply card_le_card_of_injOn (fun r : ContactPath => (r.s, r.t))
  · intro r hmem
    obtain ⟨hp, he⟩ := mem_filter.mp hmem
    obtain ⟨a', b', _, _⟩ := h.labels (hr r hp)
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact mem_product.mpr ⟨product_label (ha _ a') (ha _ a) (ha _ c) h₁,
      product_label (ha _ b') (ha _ b) (ha _ d) h₂⟩
  · intro r hmem r' hmem' he
    obtain ⟨hp, he₁⟩ := mem_filter.mp hmem
    obtain ⟨hp', he₂⟩ := mem_filter.mp hmem'
    obtain ⟨a', b', _, _⟩ := h.labels (hr r hp)
    have h₁ := congrArg Prod.fst (he₁.trans he₂.symm)
    have h₂ := congrArg Prod.snd (he₁.trans he₂.symm)
    have h₃ := congrArg Prod.fst he
    have h₄ := congrArg Prod.snd he
    exact h.unique_path ht (hr r hp) (hr r' hp') (hs r hp) (hx r hp r' hp')
      (hy r hp r' hp') h₃ h₄ (product_cancel (ha _ a') h₃ h₁) (product_cancel (ha _ b') h₄ h₂)

theorem Supports.card_products (h : Supports I g A out) (ht : TwoCells I g)
    (ha : ∀ p ∈ A, Nat.Prime p) (hr : ∀ r ∈ P, InRow out r)
    (hs : ∀ r ∈ P, Separated r)
    (hx : ∀ r ∈ P, ∀ r' ∈ P, r.x = r'.x) (hy : ∀ r ∈ P, ∀ r' ∈ P, r.y = r'.y) :
    P.card ≤ 4 * (P.image products).card := by
  calc
    _ = ∑ u ∈ P.image products, (P.filter fun r => products r = u).card :=
      card_eq_sum_card_fiberwise fun _ => mem_image_of_mem products
    _ ≤ ∑ _u ∈ P.image products, 4 := sum_le_sum (h.multiplicity ht ha hr hs hx hy)
    _ = _ := by simp [mul_comm]

end HXMS19.LiftGraph
end
