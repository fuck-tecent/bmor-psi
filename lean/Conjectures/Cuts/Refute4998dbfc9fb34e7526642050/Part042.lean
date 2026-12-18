import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part041

open IntermediateField
open MeasureTheory

namespace Port322
section Source356
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
open WireGeometry Filter
variable {S : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def budget {p : S → Plane} (hp : Function.Injective p) {P : ℝ} (hP : 0 < P) :
    Basket S .mod {x : S × S // x.1 ≠ x.2} where
  letter x := (Raw.edge x.val.1 x.val.2 (Fin 2)).obj
  allowed _ := Raw.edge_allowed _ _
  weight x := dist (p x.val.1) (p x.val.2) / P
  pos x := div_pos (dist_pos.mpr (hp.ne x.property)) hP
open Classical
section Budget
variable {p : S → Plane} (hp : Function.Injective p) {P : ℝ} (hP : 0 < P)
variable [Fintype S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma budget_price {v} (hv : letI := @Traj.monoidData; letI := @Traj.supData; IsPrice Tx v)
    (hd : ∀ a b, distOf v a b = dist (p a) (p b)) :
    v (budget hp hP).traj ≤ P := by
  let _lct := @Traj.monoidData
  let _lcs := @Traj.supData
  refine (budget hp hP).price_le hv hP.le ?_
  rintro ⟨⟨a, b⟩, _⟩
  change distOf v a b ≤ dist (p a) (p b) / P * P
  rw [div_mul_cancel₀ _ hP.ne', hd]
variable [Nonempty S] [PriceGeometry]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma dist_le_budget {w : Traj S .strict → ℝ} (hw : letI := @Traj.monoidData; letI := @Traj.supData; IsPrice Tx w) (a b : S) :
    distOf w a b ≤
      w (budget hp hP).asStrict.traj / P * dist (p a) (p b) := by
  let _lct := @Traj.monoidData
  let _lcs := @Traj.supData
  by_cases e : a = b
  · subst b
    rw [hw.wireLaws.self, dist_self, mul_zero]
  rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
  exact (budget hp hP).asStrict.price_letter_le hw ⟨⟨a, b⟩, e⟩
variable [MetricResults]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma budget_tx {I : Type} [Fintype I] (b : Basket S .strict I)
    (h : ∀ i, ∃ (r : Raw S) (c : ℝ), r.obj = b.letter i ∧
      TP (r.lay.map p) r.val c ∧ c / P ≤ b.weight i) :
    Tx b.traj (budget hp hP).asStrict.traj := by
  let _lct := @Traj.monoidData
  let _lcs := @Traj.supData
  let _lcr := @Raw.finite
  apply b.stable.compare (Basket.stable _)
  intro w hw
  refine b.price_le hw (hw.nonneg tx_compatible _) (fun i => ?_)
  obtain ⟨r, c, he, ht, hc⟩ := h i
  rw [← he, ← valOf_raw (w := w)]
  refine (hw.val_tp hp (div_nonneg (hw.nonneg tx_compatible _) hP.le)
    (dist_le_budget hp hP hw) r.ne_zero ht).trans ?_
  rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hc (hw.nonneg tx_compatible _)
include hp in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma nonneg_of_tp {r : Raw S} {c : ℝ} (h : TP (r.lay.map p) r.val c) : 0 ≤ c := by
  let _lct := @Traj.monoidData
  let _lcs := @Traj.supData
  let _lcr := @Raw.finite
  have g := isPrice_zero.val_tp hp zero_le_one (fun _ _ => by
    rw [one_mul]; exact dist_nonneg) r.ne_zero h
  rw [one_mul, valOf_raw] at g
  exact g
end Budget
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Avail.zero {X : Type} {L : Layout S X} {A : Set (Obj S)} {k : ℕ}
    (h : A.Nonempty) : Avail A L k 0 := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact ⟨r, hx, _, Layout.pure_const _ 0, fun _ => by rw [norm_zero]; exact B_nn _, by simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Raw.exists_one {r : Raw S} (h : r.obj.Allowed .mod) : ∃ x, r.val x = 1 :=
  let ⟨x, hx⟩ := r.exists_ne
  ⟨x, (Obj.allowed_obj.mp h rfl x).resolve_left hx⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Sim.trim_powers {A : Set (Obj S)} {p h k n N : ℕ} {r t : Raw S}
    (hs : Sim .mod A p h k t.lay t.val)
    (hr : r.obj.Allowed .mod) (he : letI := @Obj.monoidData; t.obj = r.obj ^ N) (hle : n ≤ N) :
    Sim .mod A p h k (r.power n).lay (r.power n).val := by
  let _lco := @Obj.monoidData
  let u := r.power (N-n)
  let s := r.power n
  obtain ⟨x, hx⟩ := Raw.exists_one (r := u)
    (by rw [Raw.power_obj]; exact hr.pow _)
  have he' : t.obj = (s.prod u).obj := by
    unfold s u
    rw [he, Raw.prod_obj, Raw.power_obj, Raw.power_obj, ← pow_add, Nat.add_sub_of_le hle]
  have hf : s.lay.Local (s.prod u).lay (fun y => (y, x)) :=
    s.lay.local_id.prod (s.lay.local_const u.lay x)
  exact ((hs.iso he').pull hf).congr (fun y => show s.val y * u.val x = _ by rw [hx, mul_one])
namespace Discount
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Model (S : Type) (W : Wires Plane) where
  p : S → Plane
  inj : Function.Injective p
  f : Plane → S
  eq : ∀ x ∈ endpoints W, p (f x) = x
variable {W : Wires Plane} (M : Model S W)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev target := (Raw.wires W).map M.f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma allowed : (target M).obj.Allowed .mod :=
  (Raw.wires_allowed W).map _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma layout_target : (target M).lay.map M.p = W.layout := by
  change ((W.layout).map M.f).map M.p = _
  rw [← Layout.map_comp]
  simp [Wires.layout, Layout.wire, Layout.map_pi, Layout.map_prod, Layout.map_atom, M.eq _ (src_mem W _), M.eq _ (dst_mem W _)]
variable {δ η : ℝ} {q : ℕ} (D : BlockDiscount W δ q η)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev block :=
  let _lch := @BlockDiscount.finH
  Raw.pi (fun _ : D.H => target M)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev letter (i : {i // D.z i ≠ 0}) :=
  let _lch := @BlockDiscount.finH
  let _lce := @Wires.finE
  let _lcf := @Wires.finA
  Raw.of (block M D).lay (D.z i) i.property
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma letter_tp (i) :
    TP ((letter M D i).lay.map M.p) (letter M D i).val (D.price i) := by
  change TP ((Layout.pi fun _ => (target M).lay).map M.p) (D.z i) _
  rw [Layout.map_pi, layout_target]
  exact D.tp i
variable [Fintype S] [Nonempty S] [PriceGeometry] [MetricResults]
include M in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma price_nonneg (i : D.I) (hi : D.z i ≠ 0) : 0 ≤ D.price i :=
  nonneg_of_tp M.inj (letter_tp M D ⟨i, hi⟩)
omit [PriceGeometry] [MetricResults] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_one_sub (n : ℕ) (hn : 0 < n) (d : ℤ) :
    ((2:ℝ) ^ n)⁻¹ < ‖1 - (2:ℂ) ^ n * d‖ := by
  have h : 2 ≤ (2:ℝ) ^ n := le_self_pow₀ (by norm_num) (by omega)
  refine (inv_lt_one_of_one_lt₀ (one_lt_two.trans_le h)).trans_le ?_
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt d 0 with hd | hd
  · refine le_trans ?_ (le_abs_self _)
    rw [le_sub_comm, sub_self]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Int.cast_nonpos.mpr hd)
  · refine le_trans ?_ (neg_le_abs _)
    have := h.trans (le_mul_of_one_le_right (by positivity)
      (show (1:ℝ) ≤ d by exact_mod_cast (show 1 ≤ d by omega)))
    linarith only [this]
include M D in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma delta_le (hq : 0 < q) : δ ≤ W.cost := by
  let _lch := @BlockDiscount.finH
  let _lcj := @BlockDiscount.nonemptyH
  obtain ⟨J, hJ, h⟩ := D.expansion 1
  obtain ⟨x, hx⟩ := Raw.exists_one (Raw.wires_allowed W)
  obtain ⟨d, hd⟩ := h (fun _ _ => x)
  change W.tensor ℂ x = 1 at hx
  simp only [hx, Finset.prod_const_one, Fintype.prod_unique, mul_one] at hd
  have hne : ∑ f ∈ J, D.z (f default) (fun _ => x) ≠ 0 := by
    intro he
    rw [he, sub_zero] at hd
    exact (norm_one_sub _ (Nat.mul_pos hq Fintype.card_pos) d).not_ge hd
  obtain ⟨f, hf, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have g := hJ f hf
  rw [Fintype.sum_unique, Nat.cast_one, mul_one] at g
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    ((price_nonneg M D _ (fun he => hz (congrFun he _))).trans g)
    (Nat.cast_pos.mpr Fintype.card_pos))
variable (hδ : 0 < δ) (hP : 0 < W.cost - δ/2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def alphabet : Basket S .strict {i // D.z i ≠ 0} :=
  let _lch := @BlockDiscount.finH
  let _lcj := @BlockDiscount.nonemptyH
  {
    letter i := (letter M D i).obj
    allowed _ := Obj.allowed_strict _
    weight i := (D.price i + (Fintype.card D.H)* (δ/4)) / (W.cost-δ/2)
    pos i := div_pos (add_pos_of_nonneg_of_pos (price_nonneg M D i i.property)
      (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (by positivity))) hP }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma alphabet_tx :
    letI := @BlockDiscount.finI; Tx (alphabet M D hδ hP).traj (budget M.inj hP).asStrict.traj := by
  let _lci := @BlockDiscount.finI
  let _lch := @BlockDiscount.finH
  let _lcj := @BlockDiscount.nonemptyH
  apply budget_tx
  intro i
  exact ⟨_, _, rfl, letter_tp M D i,
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hP.le⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma word_avail (n k : ℕ)
    (hsize : letI := @BlockDiscount.finH; (W.cost-δ*3 / 4) * k * Fintype.card D.H ≤ n * (W.cost-δ/2))
    (f : Fin k → D.I)
    (hf : letI := @BlockDiscount.finH; ∑ i, D.price (f i) ≤ (W.cost-δ) * k * Fintype.card D.H) :
    letI := @BlockDiscount.finI; Avail ((alphabet M D hδ hP).traj.atN n) ((block M D).lay.pow k) 0
      (tpi fun i => D.z (f i)) := by
  let _lch := @BlockDiscount.finH
  let _lco := @Obj.monoidData
  let _lci := @BlockDiscount.finI
  by_cases hz : ∀ i, D.z (f i) ≠ 0
  swap
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    have e : (tpi fun i => D.z (f i)) = 0 :=
      funext fun _ => Finset.prod_eq_zero (Finset.mem_univ i) (congrFun hi _)
    rw [e]
    exact .zero (Traj.nonempty _ _)
  let g (i) : {j // D.z j ≠ 0} := ⟨f i, hz i⟩
  refine ⟨Raw.pi (fun i => letter M D (g i)), ?_, Realizes.refl _ _⟩
  rw [Raw.pi_obj]
  refine (alphabet M D hδ hP).menu_mono ?_
    ((alphabet M D hδ hP).word_mem Finset.univ g)
  simp only [alphabet, g, ← Finset.sum_div, div_le_iff₀ hP, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [hf, hsize]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma play (n k e : ℕ) (hn : letI := @BlockDiscount.finH; n ≤ k * Fintype.card D.H)
    (hsize : letI := @BlockDiscount.finH; (W.cost-δ*3 / 4) * k * Fintype.card D.H ≤ n * (W.cost-δ/2))
    (hc : Nat.card (Fin k → D.I) ≤ 2 ^ e) :
    letI := @BlockDiscount.finI; Play .mod (q * n) e 0 ((ray .mod (target M).obj).atN n)
      ((alphabet M D hδ hP).traj.atN n) := by
  let _lco := @Obj.monoidData
  let _lch := @BlockDiscount.finH
  let _lci := @BlockDiscount.finI
  have he : ((block M D).power k).obj = (target M).obj ^ (k * Fintype.card D.H) := by
    rw [Raw.power_obj, block, Raw.pi_obj, Finset.prod_const, Finset.card_univ, ← pow_mul,
      mul_comm]
  rw [ray_atN (allowed M), ← Raw.power_obj]
  refine Play.singleton (Sim.trim_powers ?_ (allowed M) he hn)
  obtain ⟨J, hJ, h⟩ := D.expansion k
  refine ⟨J, inferInstance, (fun f => tpi fun i => D.z (f.val i)),
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans hc,
    (fun f => word_avail M D hδ hP n k hsize f (hJ f f.property)), ?_⟩
  intro x
  obtain ⟨z, hz⟩ := h x
  rw [J.sum_subtype (p := (· ∈ J)) (fun _ => Iff.rfl), mul_assoc] at hz
  exact Close.mono ⟨(z:GaussianInt), by rw [map_intCast]; exact hz⟩
    (Nat.mul_le_mul_left q hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma run (d : ℕ) (hd : 0 < d) (he : η = (4 * d : ℝ)⁻¹) :
    letI := @BlockDiscount.finI; Run .mod q d (ray .mod (target M).obj).atN (alphabet M D hδ hP).traj.atN := by
  let _lch := @BlockDiscount.finH
  let _lci := @BlockDiscount.finI
  let _lcj := @BlockDiscount.nonemptyH
  let N := Fintype.card D.H
  have hN : 0 < N := Fintype.card_pos
  refine ⟨0, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2 * d),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((N * (W.cost-δ/2)) / (δ/4)))] with n hn hnd hndelta
  let k := n / N + 1
  have hle : n ≤ k * N := by
    rw [show k * N=n / N * N + N by dsimp [k]; rw [add_mul, one_mul]]
    exact (Nat.lt_div_mul_add hN).le
  have hge : k * N ≤ n + N := by
    dsimp [k]
    rw [add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  rw [zero_mul]
  apply play M D hδ hP n k _ hle
  · have l : (n : ℝ) ≤ (k:ℝ) * N := by exact_mod_cast hle
    have g : (k:ℝ) * N ≤ n + (N:ℝ) := by exact_mod_cast hge
    rw [div_le_iff₀ (by positivity)] at hndelta
    linarith only [hndelta, mul_le_mul_of_nonneg_right l hδ.le,
      mul_le_mul_of_nonneg_right g hP.le]
  · subst η
    apply card_small_of_rate d n hd hnd
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) D.card_le _).trans ?_
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    calc
      _ = (4 * (d:ℝ))⁻¹ * (k * N) := by rw [mul_assoc, mul_comm (k:ℝ)]
      _ ≤ (4 * (d:ℝ))⁻¹ * (2 * (n:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast show k * N ≤ 2 * n by omega
      _ = _ := by field_simp; ring
include hδ in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tx (h : ∀ q η, 0 < η → Nonempty (BlockDiscount W δ q η)) :
    Tx (ray .mod (target M).obj) (budget M.inj hP).traj := by
  let _lci := @BlockDiscount.finI
  intro q d hd
  have hpos : 0 < d * 2 := by omega
  obtain ⟨E⟩ := h (q + 1) _ (by positivity : 0 < (4 * ((d * 2 : ℕ):ℝ))⁻¹)
  exact (run M E hδ hP _ hpos rfl).compose (alphabet M E hδ hP).traj.bound
    (fun q => (alphabet_tx M E hδ hP q _ hpos).of_strict)
end Discount
open Discount
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem obstruction [PriceGeometry] [MetricResults]
    (plane : ∀ (S : Type) [Fintype S] [Nonempty S] (p : S → Plane),
      (wireFamily .mod).good (fun a b => dist (p a) (p b))) : BlockObstruction :=
  let _lct := @Traj.monoidData
  let _lcs := @Traj.supData
  let _lce := @Wires.finE
  let _lcf := @Wires.finA
  let _lcg := @Wires.nonempty
  {
    forbid W δ hδ h := by
      obtain ⟨S, _, _, p, f, hp, hr⟩ := finite_sites _ (endpoints_finite W)
      let M : Model S W := ⟨p, hp, f, hr⟩
      obtain ⟨D⟩ := h 1 1 one_pos
      have hP : 0 < W.cost-δ/2 := by linarith only [delta_le M D Nat.one_pos, hδ]
      obtain ⟨v, hv, he⟩ := plane S M.p
      have hd a b : distOf v a b = dist (M.p a) (M.p b) := congrFun (congrFun he a) b
      have eq : v (ray .mod (target M).obj) = W.cost := by
        rw [target, hv.wires_map, Wires.cost]
        exact Finset.sum_congr rfl (fun i _ => by
          rw [hd, M.eq _ (src_mem W i), M.eq _ (dst_mem W i)])
      have g := (hv.mono (tx M hδ hP h)).trans (budget_price M.inj hP hv hd)
      rw [eq] at g
      linarith only [g, hδ] }
end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end Source356
section Source357
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
namespace Square
open WireGeometry Diagonal Crossing Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev S := Fin 4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev pair (a b c d : S) (w : ℕ) :=
  (Raw.edge a b (Label w)).prod (Raw.edge c d (Label w))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev cross := pair 0 2 1 3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev horiz := pair 0 1 2 3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev vert := pair 1 2 0 3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma pair_allowed {a b c d w} :
    (pair a b c d w).obj.Allowed .mod :=
  let _lco := @Obj.monoidData
  (Raw.edge_allowed _ _).mul (Raw.edge_allowed _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma pair_pow {a b c d w} : letI := @Obj.monoidData; (pair a b c d 1).obj ^ w = (pair a b c d w).obj := by
  let _lco := @Obj.monoidData
  have e : (Fin w → Label 1) ≃ Label w :=
    Fintype.equivOfCardEq (by simp [Label])
  simp only [pair, Raw.prod_obj, mul_pow, Raw.edge_pow, Raw.edge_equiv _ _ e]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma pair_price {v} (hv : letI := @Traj.monoidData; letI := @Traj.supData; IsPrice Tx v) (a b c d : S) :
    v (ray .mod (pair a b c d 1).obj) = distOf v a b + distOf v c d := by
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  let _lcs := @Traj.supData
  rw [pair, Raw.prod_obj, ray_mul (Raw.edge_allowed _ _) (Raw.edge_allowed _ _), hv.mul]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def sides : Basket S .mod Bool where
  letter := fun
    | false => (horiz 1).obj
    | true => (vert 1).obj
  allowed := by rintro (_|_) <;> exact pair_allowed
  weight _ := 1
  pos _ := one_pos
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev boundary (u v) := (horiz u).prod (vert v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma boundary_of_mem {w x} (h : x ∈ sides.traj.atN w) :
    ∃ u v, u + v ≤ w ∧ x = (boundary u v).obj := by
  let _lco := @Obj.monoidData
  obtain ⟨p, hp, rfl⟩ := h
  refine ⟨p false, p true, ?_, ?_⟩
  · simp [Basket.cost, sides] at hp
    rw [add_comm]
    exact_mod_cast hp
  · rw [Basket.pack, Fintype.prod_bool, mul_comm]
    exact congrArg₂ (· * ·) pair_pow pair_pow
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma tx [PriceGeometry]
    (h : letI := @Traj.monoidData; letI := @Traj.supData; ∀ v : Traj S .mod → ℝ, IsPrice Tx v → ¬ NonTree (distOf v)) :
    Tx (ray .mod (cross 1).obj) sides.traj := by
  let _lct := @Traj.monoidData
  let _lcs := @Traj.supData
  refine (stable_ray pair_allowed).compare sides.stable (fun v hv => ?_)
  have hx : distOf v 0 2 + distOf v 1 3 ≤
      max (distOf v 0 1 + distOf v 2 3) (distOf v 0 3 + distOf v 2 1) :=
    le_of_not_gt fun g => h v hv ⟨_, _, _, _, g⟩
  rw [pair_price hv]
  rw [hv.wireLaws.comm 2 1, add_comm (distOf v 0 3),
    ← pair_price hv 0 1, ← pair_price hv 1 2] at hx
  have g (i) := sides.price_letter_le hv i
  have he (i) : sides.weight i = 1 := rfl
  simp only [he, one_mul] at g
  exact hx.trans (max_le (g false) (g true))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def entry (z : GaussianInt) : Bool → Bool → ℤ
  | false, false => z.re
  | false, true => -z.im
  | true, false => z.im
  | true, true => z.re
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma entry_mul (z w : GaussianInt) (i j : Bool) :
    entry (z * w) i j = ∑ b, entry z i b * entry w b j := by
  rw [Fintype.sum_bool]
  cases i <;> cases j <;> simp only [entry, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev Path := Bool × Bool × Bool
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def entryProd (a b c d : GaussianInt) (p : Path) : ℤ :=
  entry a false p.1 * entry b p.1 p.2.1 * entry c p.2.1 p.2.2 * entry d p.2.2 false
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma re_prod (a b c d : GaussianInt) :
    (a * b * c * d).re = ∑ p, entryProd a b c d p := by
  change entry (a * b * c * d) false false = _
  simp only [mul_assoc, entry_mul, Fintype.sum_prod_type, Finset.mul_sum, entryProd]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma entry_le {z : GaussianInt} {k : ℕ} (h : ‖(GaussianInt.toComplex) z‖ ≤ B k) (i j : Bool) :
    |entry z i j| ≤ 2 ^ k := by
  have hr := (Complex.abs_re_le_norm _).trans h
  have hi := (Complex.abs_im_le_norm _).trans h
  rw [GaussianInt.re_toComplex, B] at hr
  rw [GaussianInt.im_toComplex, B] at hi
  cases i <;> cases j <;> simp only [entry, abs_neg] <;>
    [exact_mod_cast hr; exact_mod_cast hi; exact_mod_cast hi; exact_mod_cast hr]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma scaled_re {a b c d : GaussianInt} {a' b' c' d' : ℂ} {k : ℕ}
    (ha : 2 ^ k * a' = (GaussianInt.toComplex) a) (hb : 2 ^ k * b' = (GaussianInt.toComplex) b)
    (hc : 2 ^ k * c' = (GaussianInt.toComplex) c) (hd : 2 ^ k * d' = (GaussianInt.toComplex) d) :
    (a'*b'*c'*d').re = ∑ p, (2:ℝ) ^ (-((k * 4 : ℕ):ℤ)) * (entryProd a b c d p : ℝ) := by
  have eq : ((2 ^ (k * 4):ℝ):ℂ) * (a'*b'*c'*d') = (GaussianInt.toComplex) (a * b * c * d) := by
    rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_ofNat,
      map_mul, map_mul, map_mul, ← ha, ← hb, ← hc, ← hd]
    ring
  have h := congrArg Complex.re eq
  rw [Complex.re_ofReal_mul, GaussianInt.re_toComplex, re_prod, Int.cast_sum] at h
  rw [← Finset.mul_sum, ← h, zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (by positivity)]
variable {u v w : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev diag (i j : Label u) (a b : Label v) : (boundary u v).X :=
  (((i, i), (j, j)), ((a, a), (b, b)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev same (x : Label w) : (cross w).X := ((x, x), (x, x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma diag_sum (g : (boundary u v).X → ℂ) :
    ∑ y, (boundary u v).val y * g y =
      ∑ i, ∑ j, ∑ a, ∑ b, g (diag i j a b) := by
  change ∑ y, (wire _ ℂ y.1.1 * wire _ ℂ y.1.2 *
    (wire _ ℂ y.2.1 * wire _ ℂ y.2.2)) * g y = _
  simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
  simp [wire, diag]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def amount (t : Term w) (x : (cross w).X) : ℝ :=
  (2:ℝ) ^ t.e * (t.contract x.1.1 x.2.1 x.1.2 x.2.2 : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma real_tables (g : S → ((boundary u v).X × (cross w).X) → ℂ)
    (hg : ∀ s, ((boundary u v).lay.prod (cross w).lay).At s (g s))
    (hwidth : u + v ≤ w) {k C : ℕ} (hk : k * 4 ≤ C * w)
    (hd : ∀ s x, Dyadic k (g s x)) (hb : ∀ s x, ‖g s x‖ ≤ B k) :
    ∃ t : Path → Term w, (∀ p, (t p).Small C) ∧
      ∀ x, (∑ y, (boundary u v).val y * ∏ s, g s (y, x)).re = ∑ p, amount (t p) x := by
  choose z hz using hd
  let T (s : S) (r r' : Bool) : Table w u v := fun x i a =>
    entry (z s (diag i i a a, same x)) r r'
  have ht s r r' x i a : |T s r r' x i a| ≤ 2 ^ (C * w) := by
    refine entry_le ?_ _ _
    rw [← hz, norm_mul, norm_pow, Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (hb _ _) (B_nn k)).trans ?_
    exact le_trans (B_add k k).symm.le (B_mono (by omega))
  refine ⟨(fun p => ⟨u, v, hwidth, T 0 false p.1, T 1 p.1 p.2.1, T 2 p.2.1 p.2.2,
    T 3 p.2.2 false, -((k * 4 : ℕ):ℤ)⟩), fun p => ⟨?_, ht _ _ _, ht _ _ _, ht _ _ _, ht _ _ _⟩, ?_⟩
  · change |-((k * 4 : ℕ):ℤ)| ≤ _
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact_mod_cast hk
  intro x
  rw [diag_sum]
  simp only [Complex.re_sum, Fin.prod_univ_four, amount, Term.contract,
    Int.cast_sum, Finset.mul_sum]
  symm
  change ∑ p : Path, ∑ i, ∑ j, ∑ a, ∑ b,
    (2:ℝ) ^ (-((k * 4 : ℕ):ℤ)) * ((entryProd (z 0 (diag i i b b, same x.1.1))
      (z 1 (diag i i a a, same x.2.1)) (z 2 (diag j j a a, same x.1.2))
      (z 3 (diag j j b b, same x.2.2)) p : ℤ):ℝ) = _
  iterate 4
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
  refine (scaled_re ?_ ?_ ?_ ?_).symm
  all_goals
    rw [← hz]
    refine congrArg _ (hg _ _ _ ?_)
    simp +decide [diag, same, cross, boundary, horiz, vert, pair, Raw.edge, Raw.prod, Raw.of,
      Layout.wire, Layout.rel_prod, Layout.rel_atom]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma tables_of_piece {k C : ℕ} {G : (cross w).X → ℂ}
    (hk : 1 ≤ k) (hc : (roundCost S * k) * 4 ≤ C * w)
    (hb : ∀ x ∈ sides.traj.atN w, x.Bounded k)
    (hg : Avail (sides.traj.atN w) (cross w).lay k G) :
    ∃ (F : (cross w).X → ℂ) (t : Path → Term w), (∀ p, (t p).Small C) ∧
      (∀ x, Close .mod k (G x) (F x)) ∧
      (∀ x, (F x).re = ∑ p, amount (t p) x) := by
  obtain ⟨r, hr, hg⟩ := hg
  obtain ⟨u, v, hwidth, eq⟩ := boundary_of_mem hr
  have hbk : (boundary u v).Bounded k :=
    Obj.bounded_obj.mp (hb _ (eq ▸ hr))
  obtain ⟨g, ha, hd, hb', he⟩ := (hg.source eq).round_factors hk hbk
  obtain ⟨t, ht, ht'⟩ := real_tables g ha hwidth hc hd hb'
  exact ⟨_, t, ht, he, ht'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma close_real {x y : ℂ} {p : ℕ} (h : Close .mod p x y) :
    ∃ z : ℤ, |x.re-y.re - 2 ^ p * z| ≤ (B p)⁻¹ := by
  obtain ⟨a, ha⟩ := h
  have g := (Complex.abs_re_le_norm _).trans ha
  rw [Complex.sub_re, Complex.sub_re, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, GaussianInt.re_toComplex] at g
  exact ⟨_, g⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma crossingRule (htx : Tx (ray .mod (cross 1).obj) sides.traj) : CrossingRule := by
  let _lco := @Obj.monoidData
  intro A D hD
  obtain ⟨L, hL⟩ := htx (A + 1) (D * 2) (by omega)
  obtain ⟨M, hM⟩ := sides.traj.bound
  let K := L + M + (A + 2)
  let C := 4 * (roundCost S * K)
  refine ⟨C, ?_⟩
  filter_upwards [hL, hM, eventually_ge_atTop (6 * D)] with w hL hM hw
  have hk : A * w + 1 + w / (D * 2) ≤ K * w := by
    unfold K
    rw [add_mul, add_mul A]
    have := Nat.div_le_self w (D * 2)
    omega
  have hc : (roundCost S * (K * w)) * 4 ≤ C * w := by
    unfold C
    rw [mul_comm, mul_assoc, mul_assoc]
  have hb : ∀ x ∈ sides.traj.atN w, x.Bounded (K * w) := fun x hx =>
    (hM x hx).mono (Nat.mul_le_mul_right _ (by unfold K; omega))
  have g := hL (cross w) (by unfold cross; rw [ray_atN pair_allowed, pair_pow]; exact Set.mem_singleton _)
  obtain ⟨I, _, G, hI, hG, he⟩ := g.mono (q := A * w + 1) (by rw [add_mul]; omega)
    le_rfl (Nat.mul_le_mul_right w (show L ≤ K by unfold K; omega))
  have hk1 : 1 ≤ K * w := Nat.mul_pos (by unfold K; omega) (by omega)
  choose F t hs hGF hF using fun i => tables_of_piece hk1 hc hb (hG i)
  let e := (Fintype.equivFin (I × Path)).symm
  refine ⟨_, (fun j => t (e j).1 (e j).2), ?_, (fun _ => hs _ _), ?_⟩
  · rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, show Fintype.card Path = 2 ^ 3 by simp [Path]]
    refine (Nat.mul_le_mul_right _ hI).trans ?_
    rw [← pow_add, ← Nat.div_div_eq_div_mul]
    have := (Nat.le_div_iff_mul_le hD).mpr hw
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro x₁ x₂ x₃ x₄
    let x : (cross w).X := ((x₁, x₃), (x₂, x₄))
    have heq : ((cross w).val x).re = if x₁=x₃ ∧ x₂=x₄ then 1 else 0 := by
      change (wire _ ℂ x.1 * wire _ ℂ x.2).re = _
      by_cases h₁ : x₁=x₃ <;> by_cases h₂ : x₂=x₄ <;> simp [wire, x, h₁, h₂]
    have h := close_real ((he x).trans (.sum hI (fun i => (hGF i x).mono hk)))
    have he' : ∑ j, amount (t (e j).1 (e j).2) x = (∑ i, F i x).re := by
      rw [e.sum_comp (fun y => amount (t y.1 y.2) x), Fintype.sum_prod_type,
        Complex.re_sum]
      simp_rw [hF]
    rw [heq, ← he'] at h
    exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma nonTree [PriceGeometry] [NoCrossing] :
    ∃ d : Distance S, (wireFamily .mod).good d ∧ NonTree d := by
  let _lct := @Traj.monoidData
  let _lcs := @Traj.supData
  by_contra! h
  exact NoCrossing.impossible (crossingRule (tx (fun v hv => h _ ⟨v, hv, rfl⟩)))
end Square
open WireGeometry Diagonal
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem assemblyStepBlock [PriceGeometry] [MetricResults] [NoCrossing] :
    BlockObstruction := by
  obtain ⟨d, hd, hnt⟩ := Square.nonTree
  exact obstruction fun _ _ _ p => MetricResults.plane _ hd hnt p
end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end Source357
end Port322
namespace Port322
section Source379
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor Filter Topology
variable {A : Type} [Field A] {I : Type*} {F : I → Type} [∀ i, Field (F i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Model (l : Filter I) (φ : ∀ i, A → F i) : Prop where
  zero : ∀ᶠ i in l, φ i 0 = 0
  one : ∀ᶠ i in l, φ i 1 = 1
  add (x y : A) : ∀ᶠ i in l, φ i (x + y) = φ i x + φ i y
  mul (x y : A) : ∀ᶠ i in l, φ i (x * y) = φ i x * φ i y
variable {l : Filter I} {φ : ∀ i, A → F i}
variable {S X Y : Type} {W : Finset S → ℝ}
namespace Model
variable (m : Model l φ)
include m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum {J : Type*} (s : Finset J) (f : J → A) :
    ∀ᶠ i in l, φ i (∑ j ∈ s, f j) = ∑ j ∈ s, φ i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.zero
  | insert a s ha ih =>
    filter_upwards [ih, m.add (f a) (∑ j ∈ s, f j)] with i hi h
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h, hi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma prod {J : Type*} (s : Finset J) (f : J → A) :
    ∀ᶠ i in l, φ i (∏ j ∈ s, f j) = ∏ j ∈ s, φ i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.one
  | insert a s ha ih =>
    filter_upwards [ih, m.mul (f a) (∏ j ∈ s, f j)] with i hi h
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h, hi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eq_zero (x : A) : ∀ᶠ i in l, φ i x = 0 ↔ x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using m.zero
  filter_upwards [m.mul x x⁻¹, m.one] with i h h1
  rw [mul_inv_cancel₀ hx, h1] at h
  exact iff_of_false (left_ne_zero_of_mul_eq_one h.symm) hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comp_zero : ∀ᶠ i in l, φ i ∘ (0 : X → A) = 0 :=
  m.zero.mono fun _ h => funext fun _ => h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pure [Finite X] {L : Layout S X} {T : X → A} (h : L.Pure T) :
    ∀ᶠ i in l, L.Pure (φ i ∘ T) := by
  obtain ⟨s, c, f, hf, h⟩ := h
  have eqn (x : X) : ∀ᶠ i in l, φ i (T x) = φ i c * ∏ a ∈ s, φ i (f a x) := by
    filter_upwards [m.mul c (∏ a ∈ s, f a x), m.prod s (fun a => f a x)] with i h₁ h₂
    rw [h, h₁, h₂]
  filter_upwards [eventually_all.mpr eqn] with i hi
  exact ⟨s, φ i c, fun a x => φ i (f a x),
    fun a x y e => congrArg (φ i) (hf a x y e), hi⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma transfer [Fintype X] [Finite Y] {T : X → A} {U : Y → A} {f : X × Y → A}
    (h : ∀ y, U y = ∑ x, T x * f (x, y)) :
    ∀ᶠ i in l, ∀ y, φ i (U y) = ∑ x, φ i (T x) * φ i (f (x, y)) := by
  rw [eventually_all]
  intro y
  filter_upwards [m.sum Finset.univ (fun x => T x * f (x, y)),
    eventually_all.mpr fun x => m.mul (T x) (f (x, y))] with i h₁ h₂
  simp only [h, h₁, h₂]
end Model
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Tracks (l : Filter I) (φ : ∀ i, A → F i)
    (w : ∀ i, AbsoluteValue (F i) ℝ) (v : AbsoluteValue A ℝ) : Prop :=
  ∀ x, ∀ᶠ i in l, w i (φ i x) = v x
variable {v : AbsoluteValue A ℝ} {w : ∀ i, AbsoluteValue (F i) ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Tracks.all (h : Tracks l φ w v) [Finite X] (T : X → A) :
    ∀ᶠ i in l, ∀ x, w i (φ i (T x)) = v (T x) :=
  eventually_all.mpr fun x => h (T x)
namespace Model
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tracks_triv (m : Model l φ) :
    Tracks l φ (fun _ => trivAV _) (trivAV A) := by
  intro x
  filter_upwards [m.eq_zero x] with i h
  rw [trivAV_apply, trivAV_apply]
  classical
  exact if_congr h rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma track_of_stable [l.NeBot] (m : Model l φ)
    (h : ∀ x, ∃ a, ∀ᶠ i in l, w i (φ i x) = a) :
    ∃ v, Tracks l φ w v := by
  choose f hf using h
  refine ⟨⟨⟨f, ?_⟩, ?_, ?_, ?_⟩, hf⟩
  · intro x y
    obtain ⟨i, hx, hy, hxy, e⟩ := ((hf x).and ((hf y).and ((hf (x*y)).and (m.mul x y)))).exists
    rw [← hxy, ← hx, ← hy, e, map_mul]
  · intro x
    obtain ⟨i, hi⟩ := (hf x).exists
    change 0 ≤ f x
    rw [← hi]
    exact (w i).nonneg _
  · intro x
    obtain ⟨i, hi, e⟩ := ((hf x).and (m.eq_zero x)).exists
    change f x = 0 ↔ _
    rw [← hi, (w i).eq_zero, e]
  · intro x y
    obtain ⟨i, hx, hy, hxy, e⟩ := ((hf x).and ((hf y).and ((hf (x+y)).and (m.add x y)))).exists
    change f (x + y) ≤ f x + f y
    rw [← hxy, ← hx, ← hy, e]
    exact (w i).add_le _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def flexPrice [l.NeBot] (m : Model l φ) (tr : Tracks l φ w v)
    (P : ∀ i, FlexPrice S (w i))
    (p : ∀ {X : Type} [Finite X], Layout S X → (X → A) → WithBot ℝ)
    (hp : ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → A),
      Tendsto (fun i => (P i).val L (φ i ∘ T)) l (𝓝 (p L T))) :
    FlexPrice S v where
  val := p
  ultra x y := by
    obtain ⟨i, hx, hy, hxy, e⟩ := ((tr x).and ((tr y).and ((tr (x+y)).and (m.add x y)))).exists
    rw [← hxy, ← hx, ← hy, e]
    exact (P i).ultra _ _
  val_eq_bot := by
    intro X _ L T
    constructor
    · intro hb
      funext x
      have h : logBot (v (T x)) ≤ p L T := by
        refine ge_of_tendsto (hp L T) ?_
        filter_upwards [tr (T x)] with i hi
        rw [← hi]
        exact (P i).entry_le_val L (φ i ∘ T) x
      simpa [hb, logBot] using h
    · rintro rfl
      exact tendsto_nhds_unique_of_eventuallyEq (hp L 0) tendsto_const_nhds
        (m.comp_zero.mono fun i hi => (P i).val_eq_bot.mpr hi)
  val_tmul := by
    intro X Y _ _ L M T U
    let _ca := continuousAddBot
    refine tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).add (hp M U)) ?_
    filter_upwards [eventually_all.mpr fun z : X × Y => m.mul (T z.1) (U z.2)] with i hi
    have he : φ i ∘ tmul T U = tmul (φ i ∘ T) (φ i ∘ U) := funext hi
    rw [he, (P i).val_tmul]
  val_smul L c T := by
    let _ca := continuousAddBot
    refine tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).const_add _) ?_
    filter_upwards [tr c, eventually_all.mpr fun x => m.mul c (T x)] with i hi h
    have he : φ i ∘ (c • T) = φ i c • (φ i ∘ T) := funext h
    rw [he, (P i).val_smul, hi]
  mono_kernel := by
    intro X Y _ _ L M T U f hf hv h
    refine le_of_tendsto_of_tendsto (hp M U) (hp L T) ?_
    filter_upwards [m.pure hf, tr.all f, m.transfer h] with i hi htr h'
    exact (P i).mono_kernel hi (fun z => (htr z).le.trans (hv z)) h'
end Model
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Converges (l : Filter I) (φ : ∀ i, A → F i)
    (P : ∀ i, FlexPrice S (w i)) (Q : FlexPrice S v) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → A),
    Tendsto (fun i => (P i).val L (φ i ∘ T)) l (𝓝 (Q.val L T))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Converges.real {P : ∀ i, FlexPrice S (w i)} {Q : FlexPrice S v}
    (h : Converges l φ P Q) (m : Model l φ)
    [Finite X] (L : Layout S X) (T : X → A) :
    Tendsto (fun i => (P i).real L (φ i ∘ T)) l (𝓝 (Q.real L T)) := by
  rcases eq_or_ne T 0 with rfl | hn
  · refine tendsto_const_nhds.congr' ((m.comp_zero (X := X)).mono fun i hi => ?_)
    simp [hi, FlexPrice.real_zero]
  rw [WithBot.isEmbedding_coe.tendsto_nhds_iff, ← Q.val_eq_real _ hn]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  refine (h L T).congr' ((m.eq_zero (T x)).mono fun i hi => (P i).val_eq_real _ ?_)
  exact Function.ne_iff.mpr ⟨x, hi.not.mpr hx⟩
namespace Model
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem price_limit [Nonempty S] {u : Ultrafilter I} (m : Model u φ)
    (tr : Tracks u φ w v) (P : ∀ i, Price W (w i)) :
    ∃ Q : Price W v, Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice := by
  classical
  let p {X : Type} [Finite X] (L : Layout S X) (T : X → A) :=
    limUnder u fun i => (P i).val L (φ i ∘ T)
  have hp {X : Type} [Finite X] (L : Layout S X) (T : X → A) :
      Tendsto (fun i => (P i).val L (φ i ∘ T)) u (𝓝 (p L T)) := by
    apply tendsto_nhds_limUnder
    let s := insert (Classical.arbitrary S) L.finite_supp.toFinset
    have hs : s.Nonempty := Finset.insert_nonempty ..
    have hL : L.supp ⊆ s := by simp [s]
    obtain ⟨b, hb⟩ := (Set.finite_range (fun x => logBot (v (T x)))).bddAbove
    let B := b + ↑(W s * Real.log (Nat.card X))
    let g i := (P i).val L (φ i ∘ T)
    have he : ∀ᶠ i in u, g i ∈ Set.Icc ⊥ B := by
      filter_upwards [tr.all T] with i hi
      exact ⟨bot_le, (P i).val_le_of_entry_le hs hL (fun x =>
        hb ⟨x, congrArg logBot (hi x).symm⟩)⟩
    obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map g)
      (le_principal_iff.mpr he)
    exact ⟨a, ha⟩
  obtain ⟨i₀, _⟩ := (u : Filter I).eventually_true.exists
  refine ⟨{
    toFlexPrice := m.flexPrice tr (fun i => (P i).toFlexPrice) p hp
    width_nonneg := (P i₀).width_nonneg
    width_singleton := (P i₀).width_singleton
    direct := ?_
  }, hp⟩
  intro X J _ _ s L T hs hL hT
  have hc := continuous_soft (I := J) ((P i₀).width_nonneg _ hs)
  refine tendsto_nhds_unique_of_eventuallyEq (hp L (∑ j, T j))
    ((hc.tendsto _).comp (tendsto_pi_nhds.mpr fun j => hp L (T j))) ?_
  filter_upwards [m.zero, eventually_all.mpr fun x => m.sum Finset.univ (fun j => T j x)]
    with i hi hsum
  have he : φ i ∘ (∑ j, T j) = ∑ j, φ i ∘ T j := funext fun x => by simp [hsum]
  rw [he]
  exact (P i).direct hs hL (fun a ha j k x y h hx hy =>
    hT a ha j k x y h (fun e => hx (by simp [e, hi])) (fun e => hy (by simp [e, hi])))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cold_limit {u : Ultrafilter I} (m : Model u φ) (P : ∀ i, ColdPrice (F i)) :
    ∃ Q : ColdPrice A, Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice := by
  obtain ⟨Q, hQ⟩ := m.price_limit m.tracks_triv fun i => (P i).toPrice
  refine ⟨⟨Q, ?_⟩, hQ⟩
  intro X _ L T a ha
  exact tendsto_nhds_unique_of_eventuallyEq (hQ _ T)
    (((continuous_scaleBot ha).tendsto _).comp (hQ L T))
    (.of_forall fun i => (P i).hom _ _ ha)
end Model
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end Source379
section Source380
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Set Topology
variable {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pointwise (P : FlexPrice S v) (T : Raw K S) : WithBot ℝ :=
  let _rf := @Raw.finite
  P.val T.lay T.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev topologyData : TopologicalSpace (FlexPrice S v) :=
  .induced pointwise inferInstance
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isEmbedding_pointwise :
    let _ft := @FlexPrice.topologyData
    IsEmbedding (pointwise (S := S) (v := v)) :=
  let _ft := @FlexPrice.topologyData
  ⟨⟨rfl⟩, by
    rintro ⟨f, _⟩ ⟨g, _⟩ h
    suffices @f = @g by cases this; rfl
    funext X _ L T
    exact congrFun h (.of L T)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem t2Data : @T2Space (FlexPrice S v) topologyData :=
  let _ft := @FlexPrice.topologyData
  isEmbedding_pointwise.t2Space
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_val [Finite X] (L : Layout S X) (T : X → K) :
    let _ft := @FlexPrice.topologyData
    Continuous (fun P : FlexPrice S v => P.val L T) :=
  let _ft := @FlexPrice.topologyData
  (continuous_apply (.of L T)).comp isEmbedding_pointwise.continuous
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_of_val {Y : Type*} [TopologicalSpace Y] {p : Y → FlexPrice S v}
    (h : ∀ {X : Type} [Finite X] (L : Layout S X) T, Continuous fun y => (p y).val L T) :
    let _ft := @FlexPrice.topologyData
    Continuous p :=
  let _ft := @FlexPrice.topologyData
  let _rf := @Raw.finite
  isEmbedding_pointwise.continuous_iff.2 (continuous_pi fun _ => h _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_real [Finite X] (L : Layout S X) (T : X → K) :
    let _ft := @FlexPrice.topologyData
    Continuous (fun P : FlexPrice S v => P.real L T) := by
  intro _ft
  by_cases h : T = 0
  · exact continuous_const.congr (f := fun _ => (⊥ : WithBot ℝ).unbotD 0)
      (fun P => congrArg (WithBot.unbotD 0) (P.val_eq_bot.2 h).symm)
  exact (WithBot.continuousOn_unbotD 0).comp_continuous
    (continuous_val L T) fun P => mt P.val_eq_bot.1 h
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isClosedEmbedding_pointwise :
    let _ft := @FlexPrice.topologyData
    IsClosedEmbedding (pointwise (S := S) (v := v)) := by
  intro _ft
  refine ⟨isEmbedding_pointwise, ?_⟩
  · refine isClosed_iff_frequently.mpr fun y hy => ?_
    let l := comap (pointwise (v := v)) (𝓝 y)
    have : l.NeBot := comap_neBot_iff_frequently.2 hy
    have t : Tendsto pointwise l (𝓝 y) := tendsto_comap
    have m : Price.Model l (fun _ => @id K) := by constructor <;> simp
    exact ⟨m.flexPrice (w := fun _ => v) (fun _ => .of_forall fun _ => rfl) id
      (fun L T => y (.of L T))
      (fun L T => tendsto_pi_nhds.mp t (.of L T)), rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isCompact_of_bddAbove {C : Set (FlexPrice S v)} (hc : let _ft := @FlexPrice.topologyData; IsClosed C)
    (h : ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → K),
      ∃ z, ∀ p ∈ C, p.val L T ≤ z) :
    let _ft := @FlexPrice.topologyData
    IsCompact C := by
  intro _ft
  let _rf := @Raw.finite
  choose hi bdd using fun T : Raw K S => h T.lay T.val
  exact (isClosedEmbedding_pointwise.isCompact_preimage
    (isCompact_univ_pi fun T => isCompact_Icc (a := ⊥) (b := hi T))).of_isClosed_subset hc
      (fun p hp T _ => ⟨bot_le, bdd T p hp⟩)
end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
end
end Source380
section Source381
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open OAI.NumberTheory.Transcendence.Tensor
variable {K S X Y : Type} [Field K] (v : AbsoluteValue K ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def logSup (T : X → K) : WithBot ℝ := ⨆ x, logBot (v (T x))
variable [Finite X] [Finite Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entry_le_logSup (T : X → K) (x : X) :
    logBot (v (T x)) ≤ logSup v T :=
  Finite.le_ciSup (fun x => logBot (v (T x))) x
omit [Finite X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logSup_le {T : X → K} {a : WithBot ℝ}
    (h : ∀ x, logBot (v (T x)) ≤ a) : logSup v T ≤ a :=
  ciSup_le' h
omit [Finite X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logSup_nonpos {T : X → K} (h : ∀ x, v (T x) ≤ 1) :
    logSup v T ≤ 0 :=
  logSup_le v fun x => (logBot_mono (v.nonneg _) (h x)).trans_eq logBot_one
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logSup_eq_bot (T : X → K) : logSup v T = ⊥ ↔ T = 0 := by
  constructor
  · intro h
    funext x
    have := entry_le_logSup v T x
    rwa [h, le_bot_iff, logBot_eq_bot, v.eq_zero] at this
  · rintro rfl
    exact le_bot_iff.mp <| logSup_le v (by simp [logBot_zero])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma add_logSup_le {a b : WithBot ℝ} {T : X → K}
    (h : ∀ x, a + logBot (v (T x)) ≤ b) : a + logSup v T ≤ b := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [(logSup_eq_bot v T).mpr (Subsingleton.elim ..)]
    simp
  obtain ⟨x, hx⟩ := Finite.exists_max (fun x => logBot (v (T x)))
  exact (add_le_add le_rfl (logSup_le v hx)).trans (h x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logSup_tmul (T : X → K) (U : Y → K) :
    logSup v (tmul T U) = logSup v T + logSup v U := by
  apply le_antisymm
  · refine logSup_le v fun i => ?_
    rw [tmul_apply, map_mul, logBot_mul]
    exact add_le_add (entry_le_logSup ..) (entry_le_logSup ..)
  · refine add_logSup_le v fun y => ?_
    rw [add_comm]
    refine add_logSup_le v fun x => ?_
    rw [add_comm, ← logBot_mul, ← map_mul]
    exact entry_le_logSup v (tmul T U) (x, y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logSup_smul (c : K) (T : X → K) :
    logSup v (c • T) = logBot (v c) + logSup v T := by
  apply le_antisymm
  · refine logSup_le v fun x => ?_
    rw [Pi.smul_apply, smul_eq_mul, map_mul, logBot_mul]
    exact add_le_add le_rfl (entry_le_logSup ..)
  · refine add_logSup_le v fun x => ?_
    rw [← logBot_mul, ← map_mul]
    exact entry_le_logSup v (c • T) x
variable {v} (hv : IsNonarchimedean v)
include hv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logBot_sum_le {I : Type*} [Fintype I] {t : I → K} {a : WithBot ℝ}
    (h : ∀ i, logBot (v (t i)) ≤ a) : logBot (v (∑ i, t i)) ≤ a := by
  rcases isEmpty_or_nonempty I with he | hn
  · simp [logBot_zero]
  obtain ⟨i, -, hi⟩ := hv.finset_image_add_of_nonempty t Finset.univ_nonempty
  exact (logBot_mono (v.nonneg _) hi).trans (h i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logSup_sum_le {I : Type*} [Fintype I] {T : I → X → K} {a : WithBot ℝ}
    (h : ∀ i, logSup v (T i) ≤ a) : logSup v (∑ i, T i) ≤ a := by
  refine logSup_le v fun x => ?_
  rw [Finset.sum_apply]
  exact logBot_sum_le hv fun i => (entry_le_logSup ..).trans (h i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cost (H : FlexPrice S (trivAV K)) : FlexPrice S v where
  ultra := hv
  val L T := H.val L T + logSup v T
  val_eq_bot := by simp [H.val_eq_bot, logSup_eq_bot]
  val_tmul L M T U := by
    rw [H.val_tmul, logSup_tmul, add_add_add_comm]
  val_smul L c T := by
    rw [H.val_smul, logSup_smul]
    by_cases hc : c = 0
    · simp [hc, logBot_zero]
    · rw [trivAV_eq_one hc, logBot_one, zero_add, add_left_comm]
  mono_kernel hk hi h := by
    refine add_le_add (H.mono_kernel hk (fun _ => trivAV_le_one _) h) ?_
    refine logSup_le v fun y => ?_
    rw [h]
    refine logBot_sum_le hv fun x => ?_
    rw [map_mul]
    exact (logBot_mono (mul_nonneg (v.nonneg _) (v.nonneg _))
      (mul_le_of_le_one_right (v.nonneg _) (hi _))).trans (entry_le_logSup ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cost_val (H : FlexPrice S (trivAV K)) (L : Layout S X) (T : X → K) :
    (cost hv H).val L T = H.val L T + logSup v T := rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end Source381
section Source382
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
variable {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def offers (f : A → ℝ) (x : A) : Set ℝ :=
  {r | ∃ (I : Type) (_ : Fintype I) (y : I → A), ∑ i, y i = x ∧
    r = ∑ i, f (y i)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def hull (f : A → ℝ) (x : A) := sInf (offers f x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma single_mem_offers (f : A → ℝ) (x : A) : f x ∈ offers f x :=
  ⟨Unit, inferInstance, fun _ => x, by rw [Fintype.sum_unique], by rw [Fintype.sum_unique]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma offers_nonempty (f : A → ℝ) (x : A) : (offers f x).Nonempty :=
  ⟨_, single_mem_offers ..⟩
variable {f : A → ℝ} {g : B → ℝ} (hf : ∀ x, 0 ≤ f x)
include hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma offers_lower (x : A) : 0 ∈ lowerBounds (offers f x) := by
  rintro _ ⟨I, _, y, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ => hf _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hull_glb (x : A) : IsGLB (offers f x) (hull f x) :=
  isGLB_csInf (offers_nonempty ..) ⟨_, offers_lower hf _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hull_nonneg (x : A) : 0 ≤ hull f x := (hull_glb hf _).2 (offers_lower hf _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hull_le (x : A) : hull f x ≤ f x := (hull_glb hf _).1 (single_mem_offers ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hull_zero : hull f 0 = 0 := by
  refine le_antisymm ((hull_glb hf _).1 ?_) (hull_nonneg hf _)
  exact ⟨Empty, inferInstance, 0, by simp, by simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hull_add_le (x y : A) :
    hull f (x + y) ≤ hull f x + hull f y := by
  apply ((hull_glb hf _).add (hull_glb hf _)).2
  rintro _ ⟨_, ⟨I, _, z, rfl, rfl⟩, _, ⟨J, _, u, rfl, rfl⟩, rfl⟩
  exact (hull_glb hf _).1 ⟨I ⊕ J, inferInstance, Sum.elim z u, by simp, by simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hull_sum_le {I : Type*} (s : Finset I) (x : I → A) :
    hull f (∑ i ∈ s, x i) ≤ ∑ i ∈ s, hull f (x i) :=
  Finset.apply_prod_le_sum_apply (α := Multiplicative A) (f := fun i => .ofAdd (x i)) s
    (fun x => hull f x.toAdd) (hull_zero hf).le (fun _ _ => hull_add_le hf ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hull_map_le_mul (hg : ∀ y, 0 ≤ g y) (e : A →+ B) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ x, g (e x) ≤ r * f x) (x : A) :
    hull g (e x) ≤ r * hull f x := by
  apply ((hull_glb hf _).mul_left hr).2
  rintro _ ⟨_, ⟨I, _, y, rfl, rfl⟩, rfl⟩
  dsimp only
  rw [map_sum, Finset.mul_sum]
  exact (hull_sum_le hg ..).trans <| Finset.sum_le_sum fun _ _ =>
    (hull_le hg _).trans (h _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hull_map_le (hg : ∀ y, 0 ≤ g y) (e : A →+ B)
    (h : ∀ x, g (e x) ≤ f x) (x : A) :
    hull g (e x) ≤ hull f x := by
  rw [← one_mul (hull f x)]
  exact hull_map_le_mul hf hg e zero_le_one (by simpa) x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end Source382
section Source383
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Filter Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Extract (X : Type*) where
  ok : (X → ℝ) → Prop
  e : X
  act : X → X → X
  nonneg {p} : ok p → ∀ y, 0 ≤ p y
  smul {p} : ok p → ∀ c : ℝ, 0 ≤ c → ok (c • p)
  add {p q} : ok p → ok q → ok (p + q)
  shift {p} : ok p → ∀ x, ok (p ∘ act x)
  unit {p} : ok p → ∀ x, p (act x e) = p x
  commute {p} : ok p → ∀ x y z, p (act x (act y z)) = p (act y (act x z))
  bound (x) : ∃ C, ∀ p, ok p → p x ≤ C * p e
  closed : IsClosed {p | ok p}
namespace Extract
variable {X : Type*} (E : Extract X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def slice : Set (X → ℝ) := {p | E.ok p ∧ p E.e = 1}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma compact : IsCompact E.slice := by
  choose C h using E.bound
  have K := isCompact_univ_pi (fun x => isCompact_Icc (a := (0:ℝ)) (b := C x))
  refine K.of_isClosed_subset (E.closed.inter (isClosed_eq (continuous_apply E.e) continuous_const)) ?_
  intro p hp x _
  exact ⟨E.nonneg hp.1 x, by simpa [hp.2] using h x p hp.1⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def half (x : X) (a b : ℝ) : Set (X → ℝ) :=
  {p | ∀ z, a * p z ≤ b * p (E.act x z)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def split (x : X) (a : ℝ) := E.half x a 1 ∪ E.half x (-a) (-1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma closed_half (x : X) (a b : ℝ) : IsClosed (E.half x a b) := by
  unfold half; rw [Set.ofPred_forall]; exact isClosed_iInter fun z => isClosed_le (by fun_prop) (by fun_prop)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma closed_split (x : X) (a : ℝ) : IsClosed (E.split x a) :=
  (E.closed_half ..).union (E.closed_half ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def keeps (p q : X → ℝ) : Prop := ∀ x a b, p ∈ E.half x a b → q ∈ E.half x a b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma keeps_smul {p q : X → ℝ} (h : E.keeps p q) (c : ℝ) (hc : 0 ≤ c) : E.keeps p (c • q) := by
  intro x a b hp z
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (h x a b hp z) hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma keeps_add {p q r : X → ℝ} (h : E.keeps p q) (g : E.keeps p r) : E.keeps p (q + r) := by
  intro x a b hp z
  rw [Pi.add_apply, Pi.add_apply, mul_add, mul_add]
  exact add_le_add (h x a b hp z) (g x a b hp z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma keeps_shift {p q : X → ℝ} (hq : E.ok q) (h : E.keeps p q) (y : X) :
    E.keeps p (q ∘ E.act y) := by
  intro x a b hp z
  rw [Function.comp_apply, Function.comp_apply, E.commute hq y x]
  exact h x a b hp _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def growth (p : X → ℝ) (x : X) (b : ℝ) : Prop :=
  ∃ᶠ n in atTop, b ^ n ≤ p ((E.act x)^[n] E.e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma step {p} (hp : p ∈ E.slice) (x : X) {b : ℝ} (hb : 0 < b) :
    ∃ q ∈ E.slice, E.keeps p q ∧ q ∈ E.split x b ∧
      (E.growth p x b → q ∈ E.half x b 1) := by
  let f (n : ℕ) (y : X) := p ((E.act x)^[n] y) / b ^ n
  have f0 : f 0 = p := by ext; simp [f]
  have fs (n) : f (n+1) = b⁻¹ • (f n ∘ E.act x) := by
    ext; simp only [f, Function.iterate_succ_apply, pow_succ, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul, div_mul_eq_div_div, ← div_eq_inv_mul]
  have fo (n) : E.ok (f n) ∧ E.keeps p (f n) := by
    induction n with
    | zero => rw [f0]; exact ⟨hp.1, fun _ _ _ => id⟩
    | succ n ih =>
      rw [fs]
      exact ⟨E.smul (E.shift ih.1 x) _ (by positivity),
        E.keeps_smul (E.keeps_shift ih.1 ih.2 x) _ (by positivity)⟩
  have fn n := E.nonneg (fo n).1
  let t (n : ℕ) := ∑ i ∈ Finset.range (n+1), f i
  have t0 : t 0 = p := by simp [t, f0]
  have ts (n) : t (n+1) = t n + f (n+1) := Finset.sum_range_succ _ _
  have t1 (n) : 1 ≤ t n E.e := by
    induction n with
    | zero => rw [t0, hp.2]
    | succ n ih => rw [ts, Pi.add_apply]; exact ih.trans (le_add_of_nonneg_right (fn _ _))
  have toK (n) : E.ok (t n) ∧ E.keeps p (t n) := by
    induction n with
    | zero => rw [t0]; exact ⟨hp.1, fun _ _ _ => id⟩
    | succ n ih =>
      rw [ts]
      exact ⟨E.add ih.1 (fo _).1, E.keeps_add ih.2 (fo _).2⟩
  have tel (n) (y) : t n (E.act x y) = b * (t n y + f (n+1) y - p y) := by
    have fact (m) : f m (E.act x y) = b * f (m+1) y := by
      simp [fs, mul_inv_cancel_left₀ hb.ne']
    induction n with
    | zero => simpa [t0, f0] using fact 0
    | succ n ih =>
      rw [ts, Pi.add_apply, Pi.add_apply, ih, fact]
      ring
  let g (n) := (t n E.e)⁻¹ • t n
  have tp (n) := zero_lt_one.trans_le (t1 n)
  have gm n : g n ∈ E.slice :=
    ⟨E.smul (toK n).1 _ (inv_pos.mpr (tp n)).le, inv_mul_cancel₀ (tp n).ne'⟩
  have gk n := E.keeps_smul (toK n).2 _ (inv_pos.mpr (tp n)).le
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have ul : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨q,hq,hq'⟩ := E.compact.ultrafilter_le_nhds (u.map g)
    (le_principal_iff.mpr (show ∀ᶠ n : ℕ in u, g n ∈ E.slice from .of_forall gm))
  have tend : Tendsto g u (𝓝 q) := hq'
  have tq := tendsto_pi_nhds.mp tend
  refine ⟨q, hq, fun x a c h => (E.closed_half ..).mem_of_tendsto tend
    (.of_forall fun n => gk n x a c h), ?_⟩
  by_cases hs : Summable (fun n => f n E.e)
  · have hng : ¬E.growth p x b := by
      intro hg
      obtain ⟨n,hl,hr⟩ := (hg.and_eventually
        (hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))).exists
      exact (not_lt_of_ge ((le_div_iff₀ (pow_pos hb n)).mpr (by simpa using hl))) hr
    refine ⟨Or.inr ?_, fun h => (hng h).elim⟩
    intro y
    rw [neg_mul, neg_mul, one_mul, neg_le_neg_iff, ← add_zero (q y)]
    obtain ⟨C,hC⟩ := E.bound y
    have fz : Tendsto (fun n => f (n+1) y) u (𝓝 0) := by
      refine squeeze_zero (fun n => fn _ _) (fun n => hC _ (fo _).1) ?_
      simpa using (hs.tendsto_atTop_zero.comp ((tendsto_add_atTop_nat 1).mono_left ul)).const_mul C
    refine le_of_tendsto_of_tendsto (tq _) (((tq y).add fz).const_mul b) (.of_forall fun n => ?_)
    simp only [g, Pi.smul_apply, smul_eq_mul]
    rw [tel, mul_left_comm]
    gcongr
    rw [mul_sub, mul_add]
    exact (sub_le_self _ (mul_nonneg (inv_pos.mpr (tp n)).le (E.nonneg hp.1 y))).trans
      (add_le_add le_rfl (mul_le_of_le_one_left (fn _ _) (inv_le_one_of_one_le₀ (t1 n))))
  · suffices h : q ∈ E.half x b 1 from ⟨Or.inl h, fun _ => h⟩
    have ts' : Tendsto (fun n => t n E.e) u atTop := by
      simp only [t, Finset.sum_apply]
      exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => fn n E.e)).mp hs).comp
        ((tendsto_add_atTop_nat 1).mono_left ul)
    intro y
    rw [one_mul, ← sub_zero (q y), ← zero_mul (p y)]
    refine le_of_tendsto_of_tendsto (((tq y).sub
      (ts'.inv_tendsto_atTop.mul_const (p y))).const_mul b) (tq _) (.of_forall fun n => ?_)
    simp only [g, Pi.smul_apply, smul_eq_mul, Pi.inv_apply]
    rw [tel, ← mul_sub, mul_left_comm b]
    gcongr
    · exact (inv_pos.mpr (tp n)).le
    · exact le_add_of_nonneg_right (fn _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma split_to_mul {q} (hq : q ∈ E.slice)
    (h : ∀ x b, 0 < b → q ∈ E.split x b) (x y : X) : q (E.act x y) = q x * q y := by
  have qn := E.nonneg hq.1
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto tendsto_const_nhds
      ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Ioi (q x)))).mul_const _) ?_
    filter_upwards [self_mem_nhdsWithin] with b (hb : q x < b)
    rcases h x b ((qn _).trans_lt hb) with inc|dec
    · have := inc E.e
      rw [E.unit hq.1, hq.2, one_mul, mul_one] at this
      exact (hb.not_ge this).elim
    · simpa using dec y
  · rcases (qn x).eq_or_lt with hx | hx
    · simpa [← hx] using qn (E.act x y)
    refine le_of_tendsto_of_tendsto
      ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Iio (q x)))).mul_const _) tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsLT hx] with b hb
    rcases h x b hb.1 with inc|dec
    · simpa using inc y
    · have := dec E.e
      rw [E.unit hq.1, hq.2, neg_one_mul, mul_one, neg_le_neg_iff] at this
      exact (hb.2.not_ge this).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem find {p} (hp : p ∈ E.slice) (x : X) :
    ∃ q ∈ E.slice, (∀ y z, q (E.act y z) = q y * q z) ∧
      ∀ b, q x < b → ∀ᶠ n in atTop, p ((E.act x)^[n] E.e) < b ^ n := by
  classical
  let B := {r : ℝ // 0 < r ∧ E.growth p x r}
  let target := ⋂ b : B, E.half x b.1 1
  have nt : (E.slice ∩ target).Nonempty := by
    refine E.compact.inter_iInter_nonempty _ (fun _ => E.closed_half ..) (fun s => ?_)
    rcases s.eq_empty_or_nonempty with rfl|hne
    · exact ⟨p,hp,by simp⟩
    let b := s.max' hne
    obtain ⟨q,hq,_,_,h⟩ := E.step hp x b.property.1
    refine ⟨q,hq,Set.mem_iInter₂.mpr fun a ha z => ?_⟩
    exact (mul_le_mul_of_nonneg_right (show a.1 ≤ b.1 from s.le_max' a ha)
      (E.nonneg hq.1 _)).trans (h b.property.2 z)
  have ct : IsCompact (E.slice ∩ target) :=
    E.compact.inter_right (isClosed_iInter fun _ => E.closed_half ..)
  refine Exists.elim (ct.inter_iInter_nonempty
    (fun a : X × {r : ℝ // 0 < r} => E.split a.1 a.2.1) (fun _ => E.closed_split ..) ?_) ?_
  swap
  · rintro q ⟨⟨hq,ht⟩,hs⟩
    refine ⟨q,hq,E.split_to_mul hq (fun y a ha => Set.mem_iInter.mp hs ⟨y,a,ha⟩), ?_⟩
    intro b hb
    by_contra! hg
    have := Set.mem_iInter.mp ht ⟨b,(E.nonneg hq.1 x).trans_lt hb,hg⟩ E.e
    change b * _ ≤ _ at this
    rw [hq.2, E.unit hq.1, mul_one, one_mul] at this
    exact hb.not_ge this
  · intro s
    induction s using Finset.induction with
    | empty => simpa using nt
    | @insert a s _ ih =>
      obtain ⟨q', ⟨hq',ht'⟩, hs'⟩ := ih
      obtain ⟨q,hq,hk,hs,_⟩ := E.step hq' a.1 a.2.2
      refine ⟨q, ⟨hq, Set.mem_iInter.mpr fun b => hk _ _ _ (Set.mem_iInter.mp ht' b)⟩,
        Set.mem_iInter₂.mpr fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact hs
      · exact Or.imp (hk _ _ _) (hk _ _ _) (Set.mem_iInter₂.mp hs' z hz)
end Extract
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end Source383
section Source384
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open Filter OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
variable {M : Type*} [CommMonoid M] {p q : M → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def OrbitCone (p q : M → ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (a : ℝ) (b : I → ℝ) (x : M) (y : I → M),
    (∀ t, a * p (x * t) ≤ ∑ i, b i * p (y i * t)) →
      a * q x ≤ ∑ i, b i * q (y i)
namespace OrbitCone
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coeff_le (h : OrbitCone p q) {a b : ℝ} {x y : M}
    (hh : ∀ t, a * p (x * t) ≤ b * p (y * t)) :
    a * q x ≤ b * q y := by
  simpa using h a (fun _ : Unit => b) x (fun _ => y) (by simpa using hh)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma le_mul (h : OrbitCone p q) {b : ℝ} {x y : M}
    (hh : ∀ t, p (x * t) ≤ b * p (y * t)) :
    q x ≤ b * q y := by
  rw [← one_mul (q x)]
  apply h.coeff_le
  simpa using hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma le (h : OrbitCone p q) {x y : M}
    (hh : ∀ t, p (x * t) ≤ p (y * t)) : q x ≤ q y := by
  rw [← one_mul (q y)]
  apply h.le_mul
  simpa using hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bound (h : OrbitCone p q) (hq : q 1 = 1) {x : M} {b : ℝ}
    (hh : ∀ t, p (x * t) ≤ b * p t) : q x ≤ b := by
  rw [← mul_one b, ← hq]
  apply h.le_mul
  simpa using hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma le_sum (h : OrbitCone p q) {I : Type} [Fintype I] {x : M} {y : I → M}
    (hh : ∀ t, p (x * t) ≤ ∑ i, p (y i * t)) :
    q x ≤ ∑ i, q (y i) := by
  simpa using h 1 (fun _ => 1) x y (by simpa using hh)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma nonneg (h : OrbitCone p q) (hp : ∀ x, 0 ≤ p x) (x : M) : 0 ≤ q x := by
  rw [← one_mul (q x), ← zero_mul (q x)]
  exact h.coeff_le fun _ => by rw [zero_mul, one_mul]; apply hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma refl (p : M → ℝ) : OrbitCone p p := by
  intro I _ a b x y h
  simpa using h 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem extract (hn : ∀ x, 0 ≤ p x) (hu : p 1 = 1)
    (hb : ∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t) (x : M) :
    ∃ q : M →* ℝ, OrbitCone p q ∧
      ∀ b, q x < b → ∀ᶠ n : ℕ in atTop, p (x ^ n) < b ^ n := by
  let E : Extract M := {
    ok := OrbitCone p
    e := 1
    act := (· * ·)
    nonneg h := h.nonneg hn
    smul h c hc I _ a b x y hh := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h a b x y hh) hc
    add h h' I _ a b x y hh := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      exact add_le_add (h a b x y hh) (h' a b x y hh)
    shift h z I _ a b x y hh :=
      h a b (z * x) (fun i => z * y i) fun t => by
        simpa only [mul_assoc, mul_left_comm z] using hh (z * t)
    unit _ _ := congrArg _ (mul_one _)
    commute _ _ _ _ := congrArg _ (mul_left_comm ..)
    bound z := by
      obtain ⟨C, h⟩ := hb z
      exact ⟨C, fun q hq => hq.le_mul (by simpa using h)⟩
    closed := by
      simp only [OrbitCone, Set.ofPred_forall]
      repeat' refine isClosed_iInter fun _ => ?_
      exact isClosed_le (by fun_prop) (by fun_prop)
  }
  obtain ⟨q, ⟨hq, h1⟩, hm, hg⟩ := E.find (p := p) ⟨refl p, hu⟩ x
  refine ⟨⟨⟨q, h1⟩, hm⟩, hq, fun b h => ?_⟩
  simpa [E] using hg b h
end OrbitCone
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end Source384
section Source385
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def expW (w : ℝ) (x : WithBot ℝ) := expBot (scaleBot w⁻¹ x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma expW_add (w x y) :
    expW w (x + y) = expW w x * expW w y := by
  simp only [expW, scaleBot_add, expBot_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma expW_zero (w) : expW w 0 = 1 := by rw [expW, scaleBot_zero, expBot_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma expW_bot (w) : expW w ⊥ = 0 := by rw [expW, scaleBot_bot, expBot_bot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma expW_nsmul (w) (n : ℕ) (x) : expW w (n • x) = expW w x ^ n := by
  induction n with
  | zero => rw [zero_smul, expW_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, expW_add, ih, pow_succ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma expW_soft {w} (hw : 0 < w) {I : Type} [Fintype I] (f : I → WithBot ℝ) :
    expW w (soft w f) = ∑ i, expW w (f i) :=
  expBot_soft hw.ne' _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma expW_nonneg (w x) : 0 ≤ expW w x := expBot_nonneg _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma expW_strictMono {w : ℝ} (hw : 0 < w) : StrictMono (expW w) :=
  expBot_strictMono.comp (scaleBot_strictMono (inv_pos.mpr hw))
variable {K S X Y : Type} [Field K] {v : AbsoluteValue K ℝ}
  (p : FlexPrice S v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev chip [Finite X] (L : Layout S X) (T : X → K) :=
  (Raw.of L T).obj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma mul_chip [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    (T : X → K) (U : Y → K) :
    let _mo := @Obj.monoidData
    chip L T * chip M U = chip (L.prod M) (tmul T U) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def rate (w : ℝ) [Finite X] (L : Layout S X) : (X → K) → ℝ :=
  hull (fun T => expW w (p.val L T))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma rate_nonneg (w) [Finite X] (L : Layout S X) (T) :
    0 ≤ rate p w L T :=
  hull_nonneg (fun _ => expW_nonneg ..) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma rate_zero (w) [Finite X] (L : Layout S X) :
    rate p w L 0 = 0 :=
  hull_zero (fun _ => expW_nonneg ..)
variable {w : ℝ} (hw : 0 < w)
include hw
section
variable [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma rate_map (e : (X → K) →+ (Y → K))
    (h : ∀ T, p.val M (e T) ≤ p.val L T) (T : X → K) :
    rate p w M (e T) ≤ rate p w L T :=
  hull_map_le (fun _ => expW_nonneg ..) (fun _ => expW_nonneg ..) e
    (fun _ => (expW_strictMono hw).monotone (h _)) T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma rate_map_mul (e : (X → K) →+ (Y → K)) {a : WithBot ℝ}
    (h : ∀ T, p.val M (e T) ≤ a + p.val L T) (T : X → K) :
    rate p w M (e T) ≤ expW w a * rate p w L T :=
  hull_map_le_mul (fun _ => expW_nonneg ..) (fun _ => expW_nonneg ..) e (expW_nonneg ..)
    (fun _ => ((expW_strictMono hw).monotone (h _)).trans_eq (expW_add ..)) T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma rate_pull {f : Y → X} (hf : M.Local L f) (T : X → K) :
    rate p w M (T ∘ f) ≤ rate p w L T :=
  rate_map p hw ⟨⟨fun T => T ∘ f, rfl⟩, fun _ _ => rfl⟩
    (fun T => p.val_pull_le T hf) T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma rate_tmul (L : Layout S X) (M : Layout S Y) (T U) :
    rate p w (L.prod M) (tmul T U) ≤ expW w (p.val L T) * rate p w M U :=
  rate_map_mul p hw
    ⟨⟨tmul T, funext fun _ => mul_zero _⟩, fun _ _ => funext fun _ => mul_add ..⟩
    (fun U => (p.val_tmul L M T U).le) U
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma rate_smul (L : Layout S X) (c : K) (T : X → K) :
    rate p w L (c • T) = expW w (logBot (v c)) * rate p w L T := by
  have h (d : K) (U : X → K) :
      rate p w L (d • U) ≤ expW w (logBot (v d)) * rate p w L U :=
    rate_map_mul p hw ⟨⟨(d • ·), smul_zero _⟩, smul_add _⟩
      (fun U => (p.val_smul L d U).le) U
  by_cases hc : c = 0
  · simp [hc, rate_zero, logBot_zero, expW_bot]
  apply le_antisymm (h ..)
  have hh := mul_le_mul_of_nonneg_left (h c⁻¹ (c • T)) (expW_nonneg w (logBot (v c)))
  rwa [inv_smul_smul₀ hc, ← mul_assoc, ← expW_add, ← logBot_mul, ← map_mul,
    mul_inv_cancel₀ hc, map_one, logBot_one, expW_zero, one_mul] at hh
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma rate_le_rel {r s : Raw K S} (h : r.Rel s) :
    let _rf := @Raw.finite
    rate p w r.lay r.val ≤ rate p w s.lay s.val := by
  intro _rf
  rcases h with ⟨e, he, h⟩ | ⟨hr, -⟩
  · rw [funext h]
    exact rate_pull p hw he _
  · rw [hr, rate_zero]
    exact rate_nonneg ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def envelope : Obj K S → ℝ :=
  let _rf := @Raw.finite
  Quotient.lift (fun r => rate p w r.lay r.val) fun _ _ h =>
    le_antisymm (rate_le_rel p hw h) (rate_le_rel p hw (Raw.Rel.symm h))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma envelope_chip [Finite X] (L : Layout S X) (T) :
    envelope p hw (chip L T) = rate p w L T := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma envelope_nonneg (x) : 0 ≤ envelope p hw x := by
  let _rf := @Raw.finite
  induction x using Obj.induct
  exact rate_nonneg ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma envelope_one :
    let _mo := @Obj.monoidData
    envelope p hw 1 = 1 := by
  intro _mo
  let L := Layout.subsingle S Unit
  let T : Unit → K := fun _ => 1
  change hull (fun U => expW w (p.val L U)) T = 1
  apply le_antisymm
  · exact (hull_le (fun _ => expW_nonneg ..) _).trans_eq (by rw [p.val_one, expW_zero])
  apply (hull_glb (fun _ => expW_nonneg ..) _).2
  rintro _ ⟨I, _, U, h, rfl⟩
  have he := congrFun h ()
  rw [Finset.sum_apply] at he
  rcases isEmpty_or_nonempty I with he' | hn
  · simp [T] at he
  obtain ⟨i, -, hi⟩ := p.ultra.finset_image_add_of_nonempty
    (fun i => U i ()) Finset.univ_nonempty
  rw [he, show T () = 1 from rfl, map_one] at hi
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => expW_nonneg ..) (Finset.mem_univ i))
  rw [← expW_zero w]
  exact (expW_strictMono hw).monotone
    ((logBot_one.symm.trans_le (logBot_mono zero_le_one hi)).trans (p.entry_le_val ..))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma envelope_bound [Finite X] (L : Layout S X) (T) (t : Obj K S) :
    let _mo := @Obj.monoidData
    envelope p hw (chip L T * t) ≤ expW w (p.val L T) * envelope p hw t := by
  intro _mo
  let _rf := @Raw.finite
  induction t using Obj.induct
  exact rate_tmul p hw ..
section
variable {p} {hw} {q : let _mo := @Obj.monoidData; Obj K S →* ℝ}
    (hq : let _mo := @Obj.monoidData; OrbitCone (envelope p hw) q)
include hq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma q_nonneg (x) :
    let _mo := @Obj.monoidData
    0 ≤ q x :=
  let _mo := @Obj.monoidData
  hq.nonneg (envelope_nonneg p hw) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma q_upper [Finite X] (L : Layout S X) (T) :
    let _mo := @Obj.monoidData
    q (chip L T) ≤ expW w (p.val L T) :=
  let _mo := @Obj.monoidData
  hq.bound (map_one q) (envelope_bound p hw L T)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma q_eq_zero [Finite X] (L : Layout S X) (T) :
    let _mo := @Obj.monoidData
    q (chip L T) = 0 ↔ T = 0 := by
  intro _mo
  constructor
  · intro h
    funext x
    have lower : expW w (logBot (v (T x))) * q 1 ≤ 1 * q (chip L T) := by
      apply hq.coeff_le
      rintro t
      obtain ⟨@⟨Y, _, M, U⟩, rfl⟩ := t.exists_rep
      rw [one_mul, one_mul]
      change _ * rate p w M U ≤ rate p w (L.prod M) (tmul T U)
      rw [← rate_smul p hw]
      exact rate_pull p hw ((M.local_const L x).prod M.local_id) (tmul T U)
    rw [map_one, mul_one, h, one_mul, ← expW_bot w, (expW_strictMono hw).le_iff_le,
      le_bot_iff, logBot_eq_bot, v.eq_zero] at lower
    exact lower
  · rintro rfl
    exact le_antisymm (by simpa [expW_bot, p.val_zero] using q_upper hq L 0) (q_nonneg hq _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma q_smul [Finite X] (L : Layout S X) (c : K) (T) :
    let _mo := @Obj.monoidData
    q (chip L (c • T)) = expW w (logBot (v c)) * q (chip L T) := by
  intro _mo
  have he (t) : envelope p hw (chip L (c • T) * t) =
      expW w (logBot (v c)) * envelope p hw (chip L T * t) := by
    obtain ⟨@⟨Y, _, M, U⟩, rfl⟩ := t.exists_rep
    change rate p w (L.prod M) (tmul (c • T) U) = _ * rate p w (L.prod M) (tmul T U)
    rw [show tmul (c • T) U = c • tmul T U from funext fun _ => mul_assoc .., rate_smul p hw]
  apply le_antisymm (hq.le_mul fun t => (he t).le)
  rw [← one_mul (q (chip L (c • T)))]
  exact hq.coeff_le fun t => by rw [one_mul, he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma q_sum [Finite X] (L : Layout S X) {I : Type} [Fintype I] (T : I → X → K) :
    let _mo := @Obj.monoidData
    q (chip L (∑ i, T i)) ≤ ∑ i, q (chip L (T i)) := by
  intro _mo
  apply hq.le_sum
  intro t
  obtain ⟨@⟨Y, _, M, U⟩, rfl⟩ := t.exists_rep
  change rate p w (L.prod M) (tmul (∑ i, T i) U) ≤ ∑ i, rate p w (L.prod M) (tmul (T i) U)
  rw [show tmul (∑ i, T i) U = ∑ i, tmul (T i) U by ext; simp [tmul_apply, Finset.sum_mul]]
  exact hull_sum_le (fun _ => expW_nonneg ..) ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma q_mono [Fintype X] [Finite Y] {L : Layout S X} {M : Layout S Y} {T U}
    {f : X × Y → K} (hf : (L.prod M).Pure f) (hi : ∀ i, v (f i) ≤ 1)
    (h : ∀ y, U y = ∑ x, T x * f (x, y)) :
    let _mo := @Obj.monoidData
    q (chip M U) ≤ q (chip L T) := by
  intro _mo
  apply hq.le
  intro t
  obtain ⟨@⟨Z, _, N, V⟩, rfl⟩ := t.exists_rep
  change rate p w (M.prod N) (tmul U V) ≤ rate p w (L.prod N) (tmul T V)
  let e : (X × Z → K) →+ (Y × Z → K) := {
    toFun A yz := ∑ x, A (x, yz.2) * f (x, yz.1)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
  }
  rw [show tmul U V = e (tmul T V) from funext fun (y, z) => by
    rw [tmul_apply, h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..]
  apply rate_map p hw e
  intro A
  have hl : ((M.prod N).prod L).Local (L.prod M) (fun t => (t.2, t.1.1)) :=
    fun _ _ _ h => ⟨h.2, h.1.1⟩
  exact p.val_le_of_pull_contract L (fun t => (t.2, t.1.2)) _
    (fun _ _ _ h => ⟨h.2, h.1.2⟩) (hf.pull hl) (fun _ => hi _) (fun _ => rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def minorant : FlexPrice S v :=
  let _mo := @Obj.monoidData
  {
    val L T := scaleBot w (logBot (q (chip L T)))
    ultra := p.ultra
    val_eq_bot := by
      intro X _ L T
      rw [scaleBot_eq_bot, logBot_eq_bot]
      exact q_eq_zero hq L T
    val_tmul L M T U := by rw [← mul_chip, map_mul, logBot_mul, scaleBot_add]
    val_smul L c T := by
      rw [q_smul hq, logBot_mul, scaleBot_add, expW, logBot_expBot,
        scaleBot_scaleBot, mul_inv_cancel₀ hw.ne', scaleBot_one]
    mono_kernel hf hi h := scaleBot_mono hw.le (logBot_mono (q_nonneg hq _) (q_mono hq hf hi h))
  }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma expW_minorant [Finite X] (L : Layout S X) (T) :
    let _mo := @Obj.monoidData
    expW w ((minorant hq).val L T) = q (chip L T) := by
  intro _mo
  simp only [minorant, expW, scaleBot_scaleBot, inv_mul_cancel₀ hw.ne',
    scaleBot_one, expBot_logBot (q_nonneg hq _)]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_minorant [Finite X] (L : Layout S X) (T : X → K) :
    ∃ m : FlexPrice S v,
      (∀ {Y : Type} [Finite Y] (M : Layout S Y) (U), m.val M U ≤ p.val M U) ∧
      (∀ {Y I : Type} [Finite Y] [Fintype I] (M : Layout S Y) (U : I → Y → K),
        m.val M (∑ i, U i) ≤ soft w (fun i => m.val M (U i))) ∧
      ∀ b : WithBot ℝ, m.val L T < b → ∀ᶠ n : ℕ in atTop,
        ∃ (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → K),
          ∑ i, U i = tpow T n ∧ soft w (fun i => p.val (L.pow n) (U i)) < n • b := by
  let _mo := @Obj.monoidData
  let _rf := @Raw.finite
  have hbound : ∀ x, ∃ C, ∀ t, envelope p hw (x * t) ≤ C * envelope p hw t := by
    intro x
    induction x using Obj.induct with
    | mk r => exact ⟨_, envelope_bound p hw r.lay r.val⟩
  obtain ⟨q, hq, hg⟩ := OrbitCone.extract (envelope_nonneg p hw) (envelope_one ..)
    hbound (chip L T)
  refine ⟨minorant hq, fun M U => ?_, fun M U => ?_, fun b hb => ?_⟩
  · rw [← (expW_strictMono hw).le_iff_le, expW_minorant]
    exact q_upper hq ..
  · rw [← (expW_strictMono hw).le_iff_le, expW_soft hw]
    simp only [expW_minorant]
    exact q_sum hq ..
  rw [← (expW_strictMono hw).lt_iff_lt, expW_minorant] at hb
  filter_upwards [hg _ hb] with n hn
  have he : chip (L.pow n) (tpow T n) = chip L T ^ n := (Raw.of L T).power_obj n
  rw [← expW_nsmul, ← he, envelope_chip, rate, hull] at hn
  obtain ⟨_, ⟨I, _, U, hU, rfl⟩, h⟩ := exists_lt_of_csInf_lt (offers_nonempty ..) hn
  refine ⟨I, inferInstance, U, hU, ?_⟩
  rwa [← (expW_strictMono hw).lt_iff_lt, expW_soft hw]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end Source385
section Source386
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open OAI.NumberTheory.Transcendence.Tensor Flat Filter
variable {K : Type} [Field K] (H : ColdPrice K) {v : AbsoluteValue K ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def BelowCost (p : FlexPrice Plane v) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → K),
    p.val L T ≤ H.val L T + logSup v T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Admissible (p : FlexPrice Plane v) : Prop :=
  BelowCost H p ∧ ∀ s : Finset Plane, s.Nonempty → p.Fold s (width s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Points (v : AbsoluteValue K ℝ) := {p : FlexPrice Plane v // Admissible H p}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compactPoints :
    let _ft := @FlexPrice.topologyData
    CompactSpace (Points H v) := by
  intro _ft
  refine isCompact_iff_compactSpace.mp <| FlexPrice.isCompact_of_bddAbove
    (C := {p : FlexPrice Plane v | Admissible H p}) ?_
    (fun L T => ⟨_, fun p hp => hp.1 L T⟩)
  change IsClosed {p : FlexPrice Plane v | Admissible H p}
  simp only [Admissible, BelowCost, FlexPrice.Fold, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (isClosed_iInter fun s => isClosed_iInter fun hs => ?_)
  · repeat' refine isClosed_iInter fun _ => ?_
    exact isClosed_le (FlexPrice.continuous_val ..) continuous_const
  · repeat' refine isClosed_iInter fun _ => ?_
    exact isClosed_le (FlexPrice.continuous_val ..)
      ((continuous_soft (H.width_nonneg s hs)).comp (continuous_pi fun _ =>
        FlexPrice.continuous_val ..))
variable {p : FlexPrice Plane v} {s : Finset Plane} {w : ℝ}
  {X : Type} [Finite X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma upper {H : ColdPrice K} (hp : BelowCost H p)
    (L : Layout Plane X) {T : X → K} (h : ∀ x, v (T x) ≤ 1) :
    p.val L T ≤ H.val L T :=
  (hp L T).trans (add_le_of_nonpos_right (logSup_nonpos v h))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cold_shared (hs : s.Nonempty) (I : Type) [Fintype I] [Nonempty I] :
    H.val (Layout.shared (Subtype.val : s → Plane) I) (shared s I K) =
      ↑(width s * Real.log (Fintype.card I)) := by
  have := hs.to_subtype
  rw [H.val_shared, Nat.card_eq_fintype_card]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma admissible_of_crude {H : ColdPrice K} (hp : BelowCost H p)
    (hc : ∀ s : Finset Plane, s.Nonempty → p.Crude s) :
    Admissible H p := by
  refine ⟨hp, fun s hs => (hc s hs).fold_of_shared hs (H.width_nonneg _ hs) ?_⟩
  intro I _ _
  rw [← cold_shared H hs I]
  exact upper hp _ (fun _ => by unfold shared; split <;> simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma cold_fold (hs : s.Nonempty) (hw : width s ≤ w) :
    H.Fold s w := by
  have h : H.Fold s (width s) := fun hL T => H.val_sum_le_soft hs hL T
  have hn := H.width_nonneg s hs
  apply (h.crude hn).fold_of_shared hs (hn.trans hw)
  intro I _ _
  rw [cold_shared H hs I]
  exact WithBot.coe_le_coe.mpr <| mul_le_mul_of_nonneg_right hw
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma split (hv : IsNonarchimedean v) (hs : s.Nonempty)
    {L : Layout Plane X} (hL : L.supp ⊆ s) (hw : width s ≤ w)
    {I : Type} [Fintype I] (U : I → X → K) {a b : ℝ}
    (h : soft w (fun i => H.val L (U i) + logSup v (U i)) ≤ ↑(a + b)) :
    ∃ Z, H.val L Z ≤ ↑a ∧ logSup v ((∑ i, U i) - Z) ≤ ↑b := by
  let C : I → X → K := fun i => if ↑b ≤ logSup v (U i) then U i else 0
  refine ⟨∑ i, C i, ?_, ?_⟩
  · rw [WithBot.coe_add] at h
    apply WithBot.le_of_add_le_add_right (WithBot.coe_ne_bot (a := b))
    refine le_trans (add_le_add (cold_fold H hs hw hL C) le_rfl) ?_
    rw [← soft_add_const]
    refine le_trans (soft_mono ((H.width_nonneg _ hs).trans hw) ?_) h
    intro i
    dsimp only [C]
    split
    · exact add_le_add le_rfl ‹_›
    · simp [H.val_zero]
  · rw [← Finset.sum_sub_distrib]
    refine logSup_sum_le hv fun i => ?_
    dsimp only [C]
    split
    · rw [sub_self, (logSup_eq_bot ..).mpr rfl]; exact bot_le
    · rw [sub_zero]; exact le_of_not_ge ‹_›
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_approx (hv : IsNonarchimedean v) (L : Layout Plane X)
    {T : X → K} (hT : T ≠ 0) :
    ∃ p : Points H v, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∃ Z, H.val (L.pow n) Z ≤ ↑(n * (H.real L T - δ)) ∧
        logSup v (tpow T n - Z) ≤ ↑(n * (p.val.real L T - H.real L T + 2 * δ)) := by
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := fun _ hx =>
    Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr hx)
  obtain ⟨w, hw⟩ := exists_gt (width s)
  have hpos := (H.width_nonneg _ hs).trans_lt hw
  obtain ⟨p, hp, hf, hg⟩ := exists_minorant (cost hv H.toFlexPrice) hpos L T
  have hadm : Admissible H p := by
    refine admissible_of_crude hp fun s' _ => ?_
    have hfold : p.Fold s' w := fun _ U => hf _ U
    exact hfold.crude hpos.le
  refine ⟨⟨p, hadm⟩, fun δ hδ => ?_⟩
  have hb : p.val L T < ↑(p.real L T + δ) := by
    rw [p.val_eq_real L hT, WithBot.coe_lt_coe]
    exact lt_add_of_pos_right _ hδ
  filter_upwards [hg _ hb] with n hn
  obtain ⟨I, _, U, he, hU⟩ := hn
  rw [← he]
  apply split H hv hs ((L.supp_pow n).trans hL) hw.le
  refine hU.le.trans_eq ?_
  rw [← WithBot.coe_nsmul, nsmul_eq_mul]
  congr 1
  ring
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end Source386
section Source387
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Setting (K : Type) [Field K] [NumberField K] where
  H : ColdPrice K
  height : H.height
  s : Finset (FinPlace K)
  t : ℝ
  pos : 0 < t
variable {K : Type} [Field K] [NumberField K]
namespace Setting
variable (C : Setting K)
section
variable (v : C.s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ultra_aux : IsNonarchimedean (fun x => v.val.abv x ^ C.t) := by
  intro x y
  rcases le_max_iff.mp (v.val.isNonarchimedean x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.val.abv.nonneg _) h C.pos.le)
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.val.abv.nonneg _) h C.pos.le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def av : AbsoluteValue K ℝ := {
  toFun x := v.val.abv x ^ C.t
  map_mul' x y := by rw [map_mul, Real.mul_rpow (v.val.abv.nonneg _) (v.val.abv.nonneg _)]
  nonneg' x := Real.rpow_nonneg (v.val.abv.nonneg _) _
  eq_zero' x := by simp [Real.rpow_eq_zero_iff_of_nonneg (v.val.abv.nonneg _), C.pos.ne']
  , add_le' _ _ := (C.ultra_aux v).add_le (fun _ => Real.rpow_nonneg (v.val.abv.nonneg _) _) }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma av_apply (x : K) : C.av v x = v.val.abv x ^ C.t := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ultra : IsNonarchimedean (C.av v) := C.ultra_aux v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma av_bound {x : K} {b : ℝ} (h : logBot (C.av v x) ≤ ↑b) :
    v.val.abv x ≤ Real.exp (b / C.t) := by
  rw [← Real.rpow_le_rpow_iff (v.val.abv.nonneg _) (Real.exp_pos _).le C.pos,
    ← Real.exp_mul, div_mul_cancel₀ _ C.pos.ne', ← C.av_apply]
  rwa [← logBot_le_logBot ((C.av v).nonneg _) (Real.exp_pos _).le, logBot_exp]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Space := (v : C.s) → Points C.H (C.av v)
variable {X Y : Type} [Finite X] [Finite Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def gap (L : Layout Plane X) (T : X → K) (v : C.s) (p : C.Space) :=
  (p v).val.real L T - C.H.real L T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def balance (L : Layout Plane X) (T : X → K) (p : C.Space) :=
  ∑ v : C.s, v.val.place.weight * C.gap L T v p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def score (L : Layout Plane X) (T : X → K) (p : C.Space) :=
  C.balance L T p + C.t * Price.arch T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_balance (L : Layout Plane X) (T) :
    let _ft := @FlexPrice.topologyData
    Continuous (C.balance L T) := by
  intro _ft
  unfold balance gap
  refine continuous_finsetSum _ fun v _ => continuous_const.mul (Continuous.sub ?_ continuous_const)
  exact (FlexPrice.continuous_real (v := C.av v) L T).comp
    (continuous_subtype_val.comp (continuous_apply v))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_score (L : Layout Plane X) (T) :
    let _ft := @FlexPrice.topologyData
    Continuous (C.score L T) :=
  let _ft := @FlexPrice.topologyData
  (C.continuous_balance ..).add continuous_const
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma score_tmul (L : Layout Plane X) (M : Layout Plane Y)
    {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    C.score (L.prod M) (tmul T U) = C.score L T + C.score M U := by
  funext p
  have add (v) : C.gap (L.prod M) (tmul T U) v p = C.gap L T v p + C.gap M U v p := by
    unfold gap
    rw [(p v).val.real_tmul L M hT hU, C.H.real_tmul L M hT hU, add_sub_add_comm]
  simp only [Pi.add_apply, score, balance, add, Price.arch_tmul hT hU,
    mul_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def scores : AddSubmonoid (C.Space → ℝ) := {
  carrier := {f | ∃ (X : Type) (_ : Finite X) (L : Layout Plane X) (T : X → K),
    T ≠ 0 ∧ (∀ x, IsIntegral ℤ (T x)) ∧ C.score L T = f}
  , add_mem' := by
    rintro _ _ ⟨X, _, L, T, hT, ht, rfl⟩ ⟨Y, _, M, U, hU, hu, rfl⟩
    exact ⟨_, inferInstance, L.prod M, tmul T U, tmul_ne_zero hT hU,
      fun _ => (ht _).mul (hu _), C.score_tmul L M hT hU⟩
  zero_mem' := by
    refine ⟨Unit, inferInstance, .subsingle _ _, 1, one_ne_zero, fun _ => isIntegral_one, ?_⟩
    funext p
    rw [score, Price.arch_unit, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [gap, FlexPrice.real, FlexPrice.real, show (1 : Unit → K) = fun _ => 1 from rfl,
      (p v).val.val_one, C.H.val_one, sub_self, mul_zero] }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma score_mem (L : Layout Plane X) {T : X → K} (hT : T ≠ 0)
    (ht : ∀ x, IsIntegral ℤ (T x)) :
    C.score L T ∈ C.scores := ⟨_, inferInstance, L, T, hT, ht, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem win {f : C.Space → ℝ} (hf : f ∈ C.scores) : ∃ p, 0 ≤ f p := by
  obtain ⟨X, _, L, T, hT, ht, rfl⟩ := hf
  choose p hp using fun v => exists_approx C.H (C.ultra v) L hT
  refine ⟨p, ?_⟩
  let g := C.gap L T
  let a (δ : ℝ) (v : C.s) := (g v p + 2 * δ) / C.t
  let b (δ : ℝ) := (∑ v : C.s, v.val.place.weight * a δ v) + Price.arch T
  have eq : C.score L T p = C.t * b 0 := by
    unfold score balance b
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [a, g]
    rw [mul_zero, add_zero, mul_left_comm, mul_div_cancel₀ _ C.pos.ne']
  rw [eq]
  have cb : Continuous b := by unfold b a; fun_prop
  refine mul_nonneg C.pos.le (ge_of_tendsto (cb.continuousWithinAt (s := Set.Ioi 0)) ?_)
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  apply C.height L hT ht C.s (a δ) hδ
  refine Eventually.frequently (eventually_all.mpr fun v => ?_)
  filter_upwards [hp v δ hδ] with n hn
  obtain ⟨Z, hZ, he⟩ := hn
  refine ⟨Z, hZ, fun x => ?_⟩
  dsimp only [a]
  rw [← mul_div_assoc]
  exact C.av_bound v ((entry_le_logSup ..).trans he)
end Setting
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end Source387
end Port322
namespace Port322
section Source533
section
noncomputable section
open Module MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
variable {V : Type} [MeasurableSpace V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma upper_envelope {ι : Type} [Countable ι] {μ : Measure V} {f : ι → V → ℝ}
    (hf : ∀ i, Integrable (f i) μ)
    (h : ∀ (s : Finset ι), ∀ hs : s.Nonempty, ∫ v, s.sup' hs f v ∂μ ≤ 0) :
    ∃ g : V → ℝ, Integrable g μ ∧ (∫ v, g v ∂μ) ≤ 0 ∧ ∀ᵐ v ∂μ, ∀ i, f i v ≤ g v := by
  classical
  cases isEmpty_or_nonempty ι
  · exact ⟨0, integrable_zero _ _ _, by simp, by simp⟩
  let a := Classical.ofNonempty (α := ι)
  let B := - ∫ v, f a v ∂μ
  have hB : 0 ≤ B := neg_nonneg.mpr <| by simpa using h {a} (by simp)
  let d (s : Finset ι) : V → ℝ := (insert a s).sup' (by simp) f - f a
  let e (s : Finset ι) v := ENNReal.ofReal (d s v)
  let u v := ⨆ s, e s v
  have hi (s : Finset ι) (hs : s.Nonempty) : Integrable (s.sup' hs f) μ :=
    Finset.sup'_induction hs f (p := fun g => Integrable g μ)
      (fun _ h₁ _ h₂ => h₁.sup h₂) (fun i _ => hf i)
  have hd s : Integrable (d s) μ := (hi _ _).sub (hf a)
  have he s : AEMeasurable (e s) μ := (hd s).aemeasurable.ennreal_ofReal
  have hm : Monotone e := by
    intro s t hst v
    apply ENNReal.ofReal_le_ofReal
    exact (sub_le_sub_right
      (Finset.sup'_mono f (Finset.insert_subset_insert a hst) (by simp)) (f a) v)
  have hub : (∫⁻ v, u v ∂μ) ≤ ENNReal.ofReal B := by
    dsimp [u]
    rw [lintegral_iSup_directed he hm.directed_le]
    refine iSup_le fun s => ?_
    have nn : 0 ≤ d s := sub_nonneg.mpr (Finset.le_sup' f (Finset.mem_insert_self ..))
    rw [← ofReal_integral_eq_lintegral_ofReal (hd s) (Filter.Eventually.of_forall nn)]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_sub' (hi _ _) (hf a)]
    simpa only [B, zero_sub] using sub_le_sub_right (h (insert a s) (by simp)) (∫ v, f a v ∂μ)
  have fin := (hub.trans_lt ENNReal.ofReal_lt_top).ne
  have hu := AEMeasurable.iSup he
  have real := integrable_toReal_of_lintegral_ne_top hu fin
  refine ⟨fun v => (u v).toReal + f a v, real.add (hf a), ?_, ?_⟩
  · rw [integral_add real (hf a), integral_toReal hu (ae_lt_top' hu fin)]
    simpa [B] using add_le_add_left (ENNReal.toReal_le_of_le_ofReal hB hub) (∫ v, f a v ∂μ)
  filter_upwards [ae_lt_top' hu fin] with v hv i
  rw [← sub_le_iff_le_add]
  refine (ENNReal.ofReal_le_iff_le_toReal hv.ne).mp ?_
  refine le_trans ?_ (le_iSup _ ({i} : Finset ι))
  exact ENNReal.ofReal_le_ofReal
    (sub_le_sub_right (Finset.le_sup' f (by simp : i ∈ insert a ({i} : Finset ι)) v) _)
variable {K ι : Type} [Field K] [Fintype ι]
  {G : GloballyValuedField K V} {τ : V → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Steps.cost (h : G.Steps τ) :
    ∀ᵐ v ∂G.μ, ∀ x : K, x ≠ 0 → G.abs v x ≠ 1 → τ v ≤ |Real.log (G.abs v x)| := by
  filter_upwards [h.discrete] with v hv x hx h1
  rcases hv x with hx₁ | hx₁
  · have hi := hv x⁻¹
    rw [map_inv₀, Real.log_inv] at hi
    rcases hi with hi | hi
    · exact (h1 (by
        rw [← Real.exp_log ((G.abs v).pos hx),
          le_antisymm hx₁ (neg_nonpos.mp hi), Real.exp_zero])).elim
    exact hi.trans (neg_le_abs _)
  exact hx₁.trans (le_abs_self _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Steps.integrable_charge (h : G.Steps τ) (y : ι → K) (hy : ∀ i, y i ≠ 0) :
    Integrable (fun v => if ∀ i, G.abs v (y i) = 1 then 0 else τ v) G.μ := by
  let s v := ∑ i, |Real.log (G.abs v (y i))|
  have hs : Integrable s G.μ := integrable_finsetSum _ fun _ _ => (G.integrable _).abs
  have hm : Integrable (fun v => min (s v) (τ v)) G.μ := by
    refine hs.mono' ((hs.aemeasurable.min h.meas).aestronglyMeasurable) ?_
    filter_upwards [h.nonneg] with v hv
    rw [Real.norm_of_nonneg (le_min (Finset.sum_nonneg fun _ _ => abs_nonneg _) hv)]
    exact min_le_left ..
  apply hm.congr
  filter_upwards [h.nonneg, h.cost] with v hv hc
  split
  · rename_i h1; simp [s, h1, hv]
  · rename_i h1
    obtain ⟨i, hi⟩ := not_forall.mp h1
    exact min_eq_right ((hc _ (hy _) hi).trans
      (Finset.single_le_sum (f := fun j => |Real.log (G.abs v (y j))|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
variable {k : Type} [Field k] [Algebra k K] [DecidableEq ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma LogJac.envelope_raw [Countable K] (hj : G.LogJac k τ) (hs : G.Steps τ)
    (E : IntermediateField k K) (x : ι → E)
    (hx : AlgebraicIndependent k x)
    (hgen : IntermediateField.adjoin k (Set.range x) = ⊤)
    (b : Basis ι E Ω[E⁄k]) :
    ∃ g : V → ℝ, Integrable g G.μ ∧ (∫ v, g v ∂G.μ) ≤ 0 ∧
      ∀ᵐ v ∂G.μ, ∀ y : ι → E,
        G.abs v (b.det (fun i => dlog k (y i)) : K) ≤
          Real.exp (g v + if ∀ i, G.abs v (y i : K) = 1 then 0 else τ v) := by
  let Good (y : ι → E) := b.det (fun i => dlog k (y i)) ≠ 0
  have nz (y : Subtype Good) (i : ι) : y.val i ≠ 0 := by
    intro h
    exact y.2 (b.det.map_coord_zero i (by simp [h, dlog_zero]))
  let f (y : Subtype Good) := G.logJacAt τ b y.val
  have hf y : Integrable (f y) G.μ :=
    (G.integrable _).sub (hs.integrable_charge _ (fun i => by exact_mod_cast nz y i))
  have hs' (s : Finset (Subtype Good)) (h : s.Nonempty) :
      ∫ v, s.sup' h f v ∂G.μ ≤ 0 := by
    have : Nonempty s := h.coe_sort
    have ineq := hj E ι x hx hgen b s
      (fun y => y.val.val) (fun y => nz y.val) (fun y => y.val.property)
    have eq (v : V) : s.sup' h f v = ⨆ y : s, f y.val v := by
      rw [Finset.sup'_apply]
      apply le_antisymm
      · exact Finset.sup'_le _ _ (fun y hy =>
          le_ciSup (f := fun y : s => f y.val v) (Set.finite_range _).bddAbove ⟨y, hy⟩)
      · exact ciSup_le (fun y => Finset.le_sup' (fun i => f i v) y.property)
    simp_rw [eq]
    exact ineq
  obtain ⟨g, hg, hi, hh⟩ := upper_envelope hf hs'
  refine ⟨g, hg, hi, ?_⟩
  filter_upwards [hh] with v hv y
  by_cases hy : b.det (fun i => dlog k (y i)) = 0
  · rw [hy]; simpa using Real.exp_nonneg _
  · exact (Real.log_le_iff_le_exp ((G.abs v).pos (by exact_mod_cast hy))).mp
      (sub_le_iff_le_add.mp (hv ⟨y, hy⟩))
end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
open KaehlerDifferential
variable {V K k ι U : Type} [MeasurableSpace V] [Field K] [Field k] [Algebra k K]
  [AddCommGroup U] [Module K U]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def localO (G : GloballyValuedField K V) (v : V) : ValuationSubring K :=
  (OAI.NumberTheory.Transcendence.Gauss.toValuation (G.abs v) (G.nonarch v)).valuationSubring
variable (k) in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lat (G : GloballyValuedField K V) (τ : V → ℝ) (v : V) : Submodule (G.localO v) Ω[K⁄k] :=
  Submodule.span _ (dlog k '' {x | τ v = 0 ∨ G.abs v x = 1})
variable {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma localO_mem {x : K} : x ∈ G.localO v ↔ G.abs v x ≤ 1 := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma lat_mem {x : K} (hx : τ v = 0 ∨ G.abs v x = 1) :
    dlog k x ∈ G.lat k τ v :=
  Submodule.subset_span ⟨x, hx, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abs_sum_le_max {s : Finset ι} {f : ι → K} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ s, G.abs v (f i) ≤ c) :
    G.abs v (∑ i ∈ s, f i) ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa
  · exact ((G.nonarch v).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
variable [Fintype ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bound_span_range {E : Type} (u : E → U) (f : MultilinearMap (RingHom.id K) (fun _ : ι => U) K)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : ι → E, G.abs v (f (u ∘ y)) ≤ c)
    (w : ι → U) (hw : ∀ i, w i ∈ Submodule.span (G.localO v) (Set.range u)) :
    G.abs v (f w) ≤ c := by
  classical
  rw [← Set.image_univ] at hw
  choose t _ a ha using fun i => (Submodule.mem_span_image_iff_exists_fun _).mp (hw i)
  change ∀ i, ∑ j, (a i j : K) • u j = w i at ha
  rw [← funext ha, f.map_sum]
  refine abs_sum_le_max hc fun r _ => ?_
  rw [f.map_smul_univ, smul_eq_mul, map_mul, map_prod]
  refine (mul_le_of_le_one_left ((G.abs v).nonneg _) ?_).trans (h _)
  exact Finset.prod_le_one₀ (fun _ _ => (G.abs v).nonneg _) (fun _ _ => (a _ _).property)
variable [DecidableEq ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cramer_bound (L : Submodule (G.localO v) U) (b : Basis ι K U)
    {c : ℝ} (hc : ∀ w : ι → U, (∀ i, w i ∈ L) → G.abs v (b.det w) ≤ c)
    (a : Basis ι K U) (ha : ∀ i, a i ∈ L)
    {x : U} (hx : x ∈ L) (i : ι) :
    G.abs v (b.det a) * G.abs v (a.repr x i) ≤ c := by
  have h := hc (Function.update (⇑a) i x) (fun j => by
    rw [Function.update_apply]
    split
    · exact hx
    · exact ha _)
  rwa [b.det.eq_smul_basis_det a, AlternatingMap.smul_apply,
       OAI.NumberTheory.Transcendence.Arith.Gauge.det_update, smul_eq_mul, map_mul] at h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sharpen {E : Type} (u : E → U) (L : Submodule (G.localO v) U) (b : Basis ι K U)
    (hL : L ≤ Submodule.span (G.localO v) (Set.range u))
    (c d : ℝ)
    (gap : ∀ x : K, Real.log (G.abs v x) ≤ 0 ∨ d ≤ Real.log (G.abs v x))
    (cheap : ∀ y : ι → E, G.abs v (b.det (u ∘ y)) ≤ Real.exp (c + d))
    (sharp : ∀ y : ι → E, (∀ i, u (y i) ∈ L) → G.abs v (b.det (u ∘ y)) ≤ Real.exp c)
    (w : ι → U) (hw : ∀ i, w i ∈ L) :
    G.abs v (b.det w) ≤ Real.exp c := by
  by_contra! bad
  obtain ⟨a, rfl⟩ := OAI.NumberTheory.Transcendence.Arith.Gauge.exists_basis_det b
    ((map_ne_zero _).mp ((Real.exp_nonneg _).trans_lt bad).ne')
  let h := bound_span_range u b.det.toMultilinearMap (Real.exp_nonneg _) cheap
  have mem (y : E) : u y ∈ L := by
    rw [← a.sum_repr (u y)]
    refine L.sum_mem fun i _ => ?_
    let x := a.repr (u y) i
    suffices hx : G.abs v x ≤ 1 from L.smul_mem (⟨x, hx⟩ : G.localO v) (hw i)
    by_contra! hx
    have hlog := (gap x).resolve_left (Real.log_pos hx).not_ge
    apply not_lt_of_ge (cramer_bound _ b h a (fun j => hL (hw j))
      (Submodule.subset_span ⟨y, rfl⟩) i)
    rw [Real.exp_add]
    exact mul_lt_mul bad ((Real.le_log_iff_exp_le (zero_lt_one.trans hx)).mp hlog)
      (Real.exp_pos _) ((G.abs v).nonneg _)
  exact bad.not_ge <| bound_span_range u b.det.toMultilinearMap (Real.exp_nonneg _)
    (fun y => sharp y (fun _ => mem _)) a (fun i => hL (hw i))
variable {E : IntermediateField k K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma chart_lift (f : U →ₗ[K] Ω[K⁄k]) (b : Basis ι K U) (b' : Basis ι E Ω[E⁄k])
    (hb : ∀ i, f (b i) = map k k E K (b' i)) :
    ∃ u : E → U, (∀ y, f (u y) = dlog k (y : K)) ∧
      ∀ y : ι → E, b.det (u ∘ y) = (b'.det (fun i => dlog k (y i)) : K) := by
  let u y := b.equivFun.symm (fun i => algebraMap E K (b'.repr (dlog k y) i))
  refine ⟨u, fun y => ?_, fun y => ?_⟩
  · rw [← IntermediateField.algebraMap_apply, ← map_dlog]
    unfold u
    rw [Basis.equivFun_symm_apply, map_sum]
    simp_rw [map_smul, hb, IsScalarTower.algebraMap_smul]
    have h := congrArg (map k k E K) (b'.sum_repr (dlog k y))
    rw [map_sum] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    exact ((map k k E K).map_smul _ _).symm
  · rw [Basis.det_apply, Basis.det_apply, ← IntermediateField.algebraMap_apply, RingHom.map_det]
    congr 1
    ext i j
    rw [Basis.toMatrix_apply, Function.comp_apply, ← Basis.equivFun_apply]
    unfold u
    rw [LinearEquiv.apply_symm_apply]
    rfl
variable [CharZero k]
omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma lat_comap_le (iso : DlogIsometry) (hk : ∀ z, algebraMap k K z ∈ G.localO v)
    (f : U →ₗ[K] Ω[K⁄k]) (hf : Function.Injective f)
    (b : Basis ι K U) (x : ι → E) (hb : ∀ i, f (b i) = D k K (x i : K))
    (u : E → U) (hu : ∀ y, f (u y) = dlog k (y : K)) :
    (G.lat k τ v).comap (f.restrictScalars (G.localO v)) ≤
      Submodule.span (G.localO v) (Set.range u) := by
  let F := f.restrictScalars (G.localO v)
  have eq : F ∘ u = fun y => dlog k (algebraMap E K y) := funext hu
  apply (Submodule.map_le_map_iff_of_injective (f := F) hf ..).mp
  rw [Submodule.map_span, ← Set.range_comp, eq]
  rintro _ ⟨w, hw, rfl⟩
  apply iso.restrict k E (G.localO v) hk (f w)
  · exact (Submodule.span_mono (Set.image_subset_range _ _) : G.lat k τ v ≤ _) hw
  · rw [← b.sum_repr w, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, hb, ← self_smul_dlog]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x i, rfl⟩))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma unit_of_lat_mem (iso : DlogIsometry) (hk : ∀ z, algebraMap k K z ∈ G.localO v)
    (hτ : τ v ≠ 0) {y : K} (hy : y ≠ 0) (hw : dlog k y ∈ G.lat k τ v) :
    G.abs v y = 1 := by
  have h : G.lat k τ v ≤
      Submodule.span (G.localO v) (dlog k '' {x | x ∈ G.localO v ∧ x⁻¹ ∈ G.localO v}) := by
    refine Submodule.span_mono (Set.image_mono ?_)
    intro x (hx : τ v = 0 ∨ G.abs v x = 1)
    simp [localO_mem, hx.resolve_left hτ]
  have hu := iso.unit k (G.localO v) hk y (h hw)
  rw [localO_mem, localO_mem, map_inv₀, inv_le_one₀ ((G.abs v).pos hy)] at hu
  exact le_antisymm hu.1 hu.2
variable (k) in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def DetBound (G : GloballyValuedField K V) (τ : V → ℝ) : Prop :=
  ∀ {ι U : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup U] [Module K U]
    {t : ι → K}, AlgebraicIndependent k t →
    ∀ (b : Basis ι K U) (f : U →ₗ[K] Ω[K⁄k]), Function.Injective f →
    (∀ i, f (b i) = D k K (t i)) →
    ∃ g : V → ℝ, Integrable g G.μ ∧ (∫ v, g v ∂G.μ) ≤ 0 ∧
      ∀ᵐ v ∂G.μ, ∀ w : ι → U, (∀ i, f (w i) ∈ G.lat k τ v) →
        G.abs v (b.det w) ≤ Real.exp (g v)
open IntermediateField Port322.IntermediateField OAI.NumberTheory.Transcendence.Fields in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma LogJac.detBound [Countable K] (hj : G.LogJac k τ) (hs : G.Steps τ)
    (hk : ∀ᵐ v ∂G.μ, ∀ z, G.abs v (algebraMap k K z) ≤ 1)
    (iso : DlogIsometry) :
    G.DetBound k τ := by
  intro I M _ _ _ _ t ht b f hf hb
  let F := adjoin k (Set.range t)
  let x (i : I) : F := ⟨t i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hx : AlgebraicIndependent k x := .of_comp F.val ht
  have ha : adjoin k (Set.range x) = ⊤ := by
    apply lift_injective F
    rw [lift_top, lift_adjoin, ← Set.range_comp]
    rfl
  have htb : IsTranscendenceBasis k x := tb_iff.mpr ⟨hx, top_unique (ha.ge.trans (le_acl _))⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let b' := kaehlerBasis htb
  obtain ⟨u, hu, hd⟩ := chart_lift f b b' (fun i => by
    rw [hb, kaehlerBasis_apply, map_D]; rfl)
  obtain ⟨g, hgi, hgn, hg⟩ := hj.envelope_raw hs F x hx ha b'
  refine ⟨g, hgi, hgn, ?_⟩
  filter_upwards [hg, hk, hs.nonneg, hs.discrete] with v hv hk' hτ gap w hw
  refine sharpen u _ b (lat_comap_le iso hk' f hf b x hb u hu) _ _ gap ?_ ?_ w hw
  · intro y
    rw [hd]
    refine (hv y).trans (Real.exp_le_exp.mpr (add_le_add (le_refl _) ?_))
    split <;> first | assumption | exact le_refl _
  · intro y hy
    rw [hd]
    by_cases hz : ∃ i, y i = 0
    · obtain ⟨i, hi⟩ := hz
      rw [b'.det.map_coord_zero i (by simp [hi, dlog_zero])]
      simpa using Real.exp_nonneg _
    refine (hv y).trans (Real.exp_le_exp.mpr ?_)
    by_cases h : τ v = 0
    · simp [h]
    have hu' (i) : G.abs v (y i : K) = 1 := by
      apply unit_of_lat_mem iso hk' h
      · exact_mod_cast not_exists.mp hz i
      rw [← hu]
      exact hy i
    rw [ite_eq_left hu', add_zero]
end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end
end Source533
end Port322

