import Conjectures.Cuts.Refuted7a1545e802587f6f53de3e5

section

noncomputable section
namespace Gn

abbrev Space (P : Finset ℕ) := (p : P) → Fin p.val

def coord (P : Finset ℕ) (F : Space P → ℝ) (z : Space P) (p : P) : ℝ :=
  F z - (1 / (p.val : ℝ)) * ∑ u : Fin p.val, F (Function.update z p u)

end Gn

end
end

section

/- A finite resolvent for the sieve with coincident roots.  Its monotonicity comes
from an induction on deleted coordinates, so no analytic representation is needed. -/

open Finset
noncomputable section
namespace Gn
namespace HitEnergy

variable {P S : Finset ℕ} {w c d : ℕ → ℝ} {b A L C X : ℝ} {p : ℕ}

def resolvent (S : Finset ℕ) (w : ℕ → ℝ) (b : ℝ) (c : ℕ → ℝ) :=
  ∑ U ∈ S.powerset, (∏ i ∈ U, c i) / (b + ∑ i ∈ U, w i)

theorem resolvent_congr (he : ∀ i ∈ S, c i = d i) :
    resolvent S w b c = resolvent S w b d := by
  refine sum_congr rfl fun U hU => ?_
  rw [prod_congr (rfl : U = U) fun i hi => he i (mem_powerset.mp hU hi)]

theorem resolvent_split (hp : p ∈ S) :
    resolvent S w b c = resolvent (S.erase p) w b c +
      c p * resolvent (S.erase p) w (b + w p) c := by
  unfold resolvent
  conv_lhs => rw [← insert_erase hp, sum_powerset_insert (notMem_erase p S)]
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro U hU
  have h : p ∉ U := fun h => notMem_erase p S (mem_powerset.mp hU h)
  rw [prod_insert h, sum_insert h]
  ring

theorem resolvent_equation (h : ∀ U ∈ S.powerset, b + ∑ i ∈ U, w i ≠ 0) :
    b * resolvent S w b c +
      (∑ i ∈ S, w i * (resolvent S w b c - resolvent (S.erase i) w b c)) =
      ∏ i ∈ S, (1 + c i) := by
  let a := fun U : Finset ℕ => (∏ i ∈ U, c i) / (b + ∑ i ∈ U, w i)
  have del (i : ℕ) : (S.erase i).powerset = S.powerset.filter (fun U => i ∉ U) := by
    ext U
    simp only [mem_filter, mem_powerset, subset_erase]
  have diff (i : ℕ) : resolvent S w b c - resolvent (S.erase i) w b c =
      ∑ U ∈ S.powerset, if i ∈ U then a U else 0 := by
    unfold resolvent
    rw [del, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro U _
    by_cases hi : i ∈ U <;> simp [hi,a]
  simp_rw [diff, mul_sum]
  rw [sum_comm, resolvent, mul_sum, ← sum_add_distrib, prod_one_add]
  apply sum_congr rfl
  intro U hU
  have hu : S.filter (fun i => i ∈ U) = U := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => mem_powerset.mp hU hi)
  simp_rw [mul_ite, mul_zero]
  rw [← sum_filter, hu, ← sum_mul]
  change b * a U + _ = _
  rw [← add_mul]
  exact mul_div_cancel₀ _ (h U hU)

def rest (p : ℕ) : ℝ := 1 / ((p:ℝ) - 1)

theorem rest_bounds (hp : p.Prime) : 0 ≤ rest p ∧ rest p ≤ 1 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold rest
  exact ⟨by have : (0:ℝ) < p - 1 := by linarith
            positivity, (div_le_one (by linarith)).mpr (by linarith)⟩

theorem prod_rest (S : Finset ℕ) : (∏ i ∈ S, rest i) = 1 / OMA32Rad2.phi S := by
  simp [rest, one_div, prod_inv_distrib, OMA32Rad2.phi]

theorem prod_rest_add (S : Finset ℕ) :
    (∏ i ∈ S, (1 + rest i)) = ∑ U ∈ S.powerset, 1 / OMA32Rad2.phi U := by
  rw [prod_one_add]
  exact sum_congr rfl fun U _ => prod_rest U

theorem prod_rest_mono (hP : ∀ i ∈ P, i.Prime) (hs : S ⊆ P) :
    (∏ i ∈ S, (1 + rest i)) ≤ ∏ i ∈ P, (1 + rest i) := by
  exact prod_le_prod_of_subset_of_one_le₀ hs
    (fun i hi => by linarith [(rest_bounds (hP i (hs hi))).1])
    (fun i hi _ => by linarith [(rest_bounds (hP i hi)).1])

theorem resolvent_bounds (hP : ∀ i ∈ S, i.Prime) (hb : 0 < b) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hc : ∀ i ∈ S, -1 ≤ c i ∧ c i ≤ rest i)
    (hC : (∏ i ∈ S, (1 + rest i)) ≤ C) :
    0 ≤ resolvent S w b c ∧ resolvent S w b c ≤ C / b := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hsum : 0 ≤ ∑ i ∈ S, w i := sum_nonneg hw
    have hden : 0 < b + ∑ i ∈ S, w i := by positivity
    have h := resolvent_equation (S := S) (w := w) (b := b) (c := c) (by
      intro U hU
      exact (add_pos_of_pos_of_nonneg hb (sum_nonneg fun i hi => hw i (mem_powerset.mp hU hi))).ne')
    have bound (i : ℕ) (hi : i ∈ S) :
        0 ≤ resolvent (S.erase i) w b c ∧ resolvent (S.erase i) w b c ≤ C / b := by
      refine ih _ (erase_ssubset hi) (fun j hj => hP j (mem_of_mem_erase hj)) (fun j hj => hw j (mem_of_mem_erase hj))
        (fun j hj => hc j (mem_of_mem_erase hj)) ?_
      apply le_trans _ hC
      exact prod_rest_mono hP (erase_subset _ _)
    have hprod : 0 ≤ ∏ i ∈ S, (1 + c i) :=
      prod_nonneg fun i hi => by linarith [(hc i hi).1]
    have hprod' : (∏ i ∈ S, (1 + c i)) ≤ C :=
      (prod_le_prod₀ (s := S) (f := fun i => 1 + c i) (fun i hi => by linarith [(hc i hi).1])
        fun i hi => add_le_add le_rfl (hc i hi).2).trans hC
    simp_rw [mul_sub] at h
    rw [sum_sub_distrib, ← sum_mul] at h
    constructor
    · have h0 : 0 ≤ ∑ i ∈ S, w i * resolvent (S.erase i) w b c :=
        sum_nonneg fun i hi => mul_nonneg (hw i hi) (bound i hi).1
      exact nonneg_of_mul_nonneg_right (a := b + ∑ i ∈ S, w i) (by linarith) hden
    · have h0 : (∑ i ∈ S, w i * resolvent (S.erase i) w b c) ≤ (∑ i ∈ S, w i) * (C / b) := by
        rw [sum_mul]
        exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (bound i hi).2 (hw i hi)
      apply le_of_mul_le_mul_left _ hden
      have hb' : b * (C / b) = C := by field_simp
      linarith

structure Data (P : Finset ℕ) (w : ℕ → ℝ) (A C L : ℝ) : Prop where
  ha : 1 ≤ A
  hc : 1 ≤ C
  hl : 0 < L
  hl' : L ≤ 1
  hp : ∀ p ∈ P, p.Prime
  hw : ∀ p ∈ P, 2 ≤ w p ∧ w p ≤ A
  prod : (∏ p ∈ P, (1 + rest p)) ≤ C
  start : 0 ≤ resolvent P w (-L) rest

variable (D : Data P w A C L)
include D

theorem grad_bounds (hp : p ∈ P) (hc : ∀ i ∈ P, -1 ≤ c i ∧ c i ≤ rest i) :
    0 ≤ resolvent (P.erase p) w (-L + w p) c ∧
    resolvent (P.erase p) w (-L + w p) c ≤ C := by
  have hb : 1 ≤ -L + w p := by linarith [D.hl', (D.hw p hp).1]
  have h := resolvent_bounds (S := P.erase p) (w := w) (c := c)
    (fun i hi => D.hp i (mem_of_mem_erase hi)) (by linarith : 0 < -L + w p)
    (fun i hi => by linarith [(D.hw i (mem_of_mem_erase hi)).1])
    (fun i hi => hc i (mem_of_mem_erase hi)) ((prod_rest_mono D.hp (erase_subset _ _)).trans D.prod)
  exact ⟨h.1, h.2.trans (div_le_self (by linarith [D.hc]) hb)⟩

theorem resolvent_mono (hc : ∀ i ∈ P, -1 ≤ c i)
    (hd : ∀ i ∈ P, d i ≤ rest i) (hle : ∀ i ∈ P, c i ≤ d i) :
    resolvent P w (-L) c ≤ resolvent P w (-L) d := by
  suffices ∀ T : Finset ℕ, T ⊆ P →
      resolvent P w (-L) c ≤ resolvent P w (-L) (fun i => if i ∈ T then d i else c i) by
    refine (this P Subset.rfl).trans_eq (resolvent_congr ?_)
    exact fun i hi => ite_eq_left hi
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    intro hs
    have hp' : p ∈ P := hs (mem_insert_self ..)
    refine (ih (fun i hi => hs (mem_insert_of_mem hi))).trans ?_
    let c' := fun i => if i ∈ T then d i else c i
    let d' := fun i => if i ∈ insert p T then d i else c i
    have he (i : ℕ) (hi : i ∈ P.erase p) : c' i = d' i := by
      simp [c', d', (mem_erase.mp hi).1]
    have hg := grad_bounds D (c := d') hp' (fun i hi => by
      dsimp [d']
      split <;> constructor <;> linarith [hc i hi, hd i hi, hle i hi])
    change resolvent P w (-L) c' ≤ resolvent P w (-L) d'
    rw [resolvent_split hp', resolvent_split (c := d') hp', resolvent_congr he,
      resolvent_congr he]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hg.1)
    simpa [c', d', hp] using hle p hp'

theorem hit_gap (hp : p ∈ P) (hc : ∀ i ∈ P, -1 ≤ c i ∧ c i ≤ rest i)
    (h : c p = -1) : 1 / A ≤ resolvent P w (-L) rest - resolvent P w (-L) c := by
  let d := fun i => if i = p then (-1:ℝ) else rest i
  have hm : resolvent P w (-L) c ≤ resolvent P w (-L) d := by
    refine resolvent_mono D (fun i hi => (hc i hi).1) ?_ ?_
    · intro i hi
      dsimp [d]
      split <;> linarith [(hc i hi).1,(hc i hi).2]
    · intro i hi
      by_cases e : i = p
      · simp [d, e, h]
      · simpa [d,e] using (hc i hi).2
  have he (i : ℕ) (hi : i ∈ P.erase p) : d i = rest i := ite_eq_right (mem_erase.mp hi).1
  have hb : 0 < -L + w p := by linarith [D.hl', (D.hw p hp).1]
  have hgrad : 1 / A ≤ resolvent (P.erase p) w (-L + w p) rest := by
    refine (one_div_le_one_div_of_le hb (by linarith [(D.hw p hp).2,D.hl])).trans ?_
    let f := fun U : Finset ℕ => (∏ i ∈ U, rest i) / (-L + w p + ∑ i ∈ U, w i)
    have hn : ∀ U ∈ (P.erase p).powerset, 0 ≤ f U := by
      intro U hU
      have hu : U ⊆ P := (mem_powerset.mp hU).trans (erase_subset _ _)
      exact div_nonneg (prod_nonneg fun i hi => (rest_bounds (D.hp i (hu hi))).1)
        (add_nonneg hb.le (sum_nonneg fun i hi => by linarith [(D.hw i (hu hi)).1]))
    have ht := single_le_sum hn (show ∅ ∈ (P.erase p).powerset by simp)
    simpa [f, resolvent] using ht
  refine le_trans ?_ (sub_le_sub_left hm _)
  rw [resolvent_split hp, resolvent_split (c := d) hp, resolvent_congr he, resolvent_congr he]
  have h0 : 0 ≤ resolvent (P.erase p) w (-L + w p) rest :=
    (one_div_nonneg.mpr (by linarith [D.ha] : 0 ≤ A)).trans hgrad
  rw [show d p = -1 by simp [d]]
  linarith [mul_nonneg (rest_bounds (D.hp p hp)).1 h0]

omit D in
def psi (r z : Space P) (i : ℕ) : ℝ :=
  if hi : i ∈ P then
    if z ⟨i,hi⟩ = r ⟨i,hi⟩ then -1 else rest i
  else rest i

omit D in
def score (w : ℕ → ℝ) (L : ℝ) (r z : Space P) : ℝ :=
  resolvent P w (-L) rest - resolvent P w (-L) (psi r z)

omit D in
def impulse (w : ℕ → ℝ) (L : ℝ) (r z : Space P) (i : P) : ℝ :=
  (1 + rest i.val) * resolvent (P.erase i.val) w (-L + w i.val) (psi r z)

omit D in
def relative (w : ℕ → ℝ) (L : ℝ) (r z : Space P) (i : P) : ℝ :=
  impulse w L r z i / score w L r z

variable {r z : Space P}

theorem psi_range (r z : Space P) : ∀ i ∈ P, -1 ≤ psi r z i ∧ psi r z i ≤ rest i := by
  intro i hi
  have h := (rest_bounds (D.hp i hi)).1
  rw [psi, dite_eq_left hi]
  split <;> constructor <;> linarith

theorem score_nonneg (r z : Space P) : 0 ≤ score w L r z :=
  sub_nonneg.mpr <| resolvent_mono D (fun i hi => (psi_range D r z i hi).1)
    (fun _ _ => le_rfl) (fun i hi => (psi_range D r z i hi).2)

theorem score_lower (h : ∃ i : P, z i = r i) : 1 / A ≤ score w L r z := by
  obtain ⟨i,hi⟩ := h
  apply hit_gap D i.property (psi_range D r z)
  rw [psi, dite_eq_left i.property]
  exact ite_eq_left hi

omit D in
theorem score_hit (h : score w L r z ≠ 0) : ∃ i : P, z i = r i := by
  by_contra! hn
  apply h
  refine sub_eq_zero.mpr (resolvent_congr ?_)
  intro i hi
  rw [psi, dite_eq_left hi, ite_eq_right (hn ⟨i,hi⟩)]

omit D in
theorem psi_update (r z : Space P) (i : P) (u : Fin i.val) (j : ℕ) (hj : j ∈ P.erase i.val) :
    psi r (Function.update z i u) j = psi r z j := by
  obtain ⟨hne, hm⟩ := mem_erase.mp hj
  have h : (⟨j,hm⟩ : P) ≠ i := fun e => hne (congrArg Subtype.val e)
  rw [psi, psi, dite_eq_left hm, dite_eq_left hm, Function.update_of_ne h]

omit D in
theorem score_update (w : ℕ → ℝ) (L : ℝ) (r z : Space P) (i : P) (u : Fin i.val) :
    score w L r (Function.update z i u) =
      score w L r z - (if z i = r i then impulse w L r z i else 0) +
        (if u = r i then impulse w L r z i else 0) := by
  unfold score impulse
  rw [resolvent_split (c := psi r (Function.update z i u)) i.property,
    resolvent_split (c := psi r z) i.property, resolvent_congr (psi_update r z i u),
    resolvent_congr (psi_update r z i u)]
  have h (v : Space P) : psi r v i.val = if v i = r i then -1 else rest i.val := by
    rw [psi,dite_eq_left i.property]
  rw [h,h, Function.update_self]
  split_ifs <;> ring

theorem impulse_bounds (r z : Space P) (i : P) :
    0 ≤ impulse w L r z i ∧ impulse w L r z i ≤ 2 * C := by
  have h := grad_bounds D i.property (psi_range D r z)
  have hr := rest_bounds (D.hp i i.property)
  exact ⟨mul_nonneg (by linarith) h.1,
    mul_le_mul (by linarith) h.2 h.1 (by norm_num)⟩

theorem relative_bounds (h : score w L r z ≠ 0) (i : P) :
    0 ≤ relative w L r z i ∧ relative w L r z i ≤ 2 * C * A := by
  have hb := impulse_bounds D r z i
  have ha : 0 < A := by linarith [D.ha]
  have hlo := score_lower D (score_hit h)
  refine ⟨div_nonneg hb.1 (score_nonneg D r z), ?_⟩
  apply le_trans (div_le_div_of_nonneg_left hb.1 (by positivity) hlo)
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hb.2 ha.le

omit D in
def debit (w : ℕ → ℝ) (L : ℝ) (r z : Space P) (i : P) : ℝ :=
  if z i = r i then relative w L r z i else 0

omit D in
def credit (w : ℕ → ℝ) (L : ℝ) (r z : Space P) (i : P) (u : Fin i.val) : ℝ :=
  if u = r i then relative w L r z i else 0

omit D in
theorem relative_update (h : score w L r z ≠ 0) (i : P) (u : Fin i.val) :
    score w L r (Function.update z i u) / score w L r z =
      1 - debit w L r z i + credit w L r z i u := by
  rw [score_update, add_div, sub_div, div_self h]
  unfold debit credit relative
  split_ifs <;> simp

omit D in
theorem sum_credit (w : ℕ → ℝ) (L : ℝ) (r z : Space P) (i : P) :
    ∑ u : Fin i.val, credit w L r z i u = relative w L r z i := by
  exact Fintype.sum_ite_eq' (r i) (fun _ => relative w L r z i)

theorem debit_nonneg (h : score w L r z ≠ 0) (i : P) : 0 ≤ debit w L r z i := by
  unfold debit
  split
  · exact (relative_bounds D h i).1
  · exact le_rfl

theorem credit_nonneg (h : score w L r z ≠ 0) (i : P) (u : Fin i.val) :
    0 ≤ credit w L r z i u := by
  unfold credit
  split
  · exact (relative_bounds D h i).1
  · exact le_rfl

theorem score_coord (r z : Space P) (i : P) :
    coord P (score w L r) z i =
      -(resolvent P w (-L) (psi r z) - resolvent (P.erase i.val) w (-L) (psi r z)) := by
  have hp : (1:ℝ) < i.val := by exact_mod_cast (D.hp i i.property).one_lt
  have hp0 : (i.val:ℝ) ≠ 0 := by linarith
  have hp1 : (i.val:ℝ) - 1 ≠ 0 := by linarith
  unfold coord
  simp_rw [score_update]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Fintype.sum_ite_eq' (r i) (fun _ => impulse w L r z i)]
  rw [resolvent_split (c := psi r z) i.property]
  have h : psi r z i.val = if z i = r i then -1 else rest i.val := by
    rw [psi,dite_eq_left i.property]
  rw [h]
  unfold impulse rest
  split_ifs <;> field_simp <;> ring

theorem score_energy (h : score w L r z ≠ 0) :
    (∑ i : P, w i.val * coord P (score w L r) z i) ≤ L * score w L r z := by
  have hn (U : Finset ℕ) (hU : U ∈ P.powerset) : -L + ∑ i ∈ U, w i ≠ 0 := by
    by_cases he : U = ∅
    · simp [he,D.hl.ne']
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
    have h2 : w i ≤ ∑ j ∈ U, w j :=
      single_le_sum (fun j hj => by linarith [(D.hw j (mem_powerset.mp hU hj)).1]) hi
    linarith [D.hl', (D.hw i (mem_powerset.mp hU hi)).1]
  have he := resolvent_equation (w := w) (c := psi r z) hn
  obtain ⟨i,hi⟩ := score_hit h
  have hz : (∏ j ∈ P, (1 + psi r z j)) = 0 := by
    apply prod_eq_zero i.property
    have h : psi r z i.val = if z i = r i then -1 else rest i.val := by
      rw [psi,dite_eq_left i.property]
    simp [h,hi]
  rw [hz] at he
  simp_rw [score_coord D, mul_neg]
  rw [sum_neg_distrib, ← sum_subtype P (fun _ => Iff.rfl)
    (fun j => w j * (resolvent P w (-L) (psi r z) - resolvent (P.erase j) w (-L) (psi r z)))]
  unfold score
  linarith [mul_nonneg D.hl.le D.start]

omit D in
theorem normalized_coord {F : Space P → ℝ} (h : F z ≠ 0) (i : P) :
    coord P F z i / F z =
      1 - (1 / (i.val : ℝ)) * ∑ u : Fin i.val, F (Function.update z i u) / F z := by
  rw [coord, sub_div, div_self h, ← sum_div, mul_div_assoc]

theorem relative_coord (h : score w L r z ≠ 0) (i : P) :
    coord P (score w L r) z i / score w L r z =
      debit w L r z i - relative w L r z i / i.val := by
  have hp : (i.val:ℝ) ≠ 0 := by exact_mod_cast (D.hp i i.property).ne_zero
  rw [normalized_coord h]
  simp_rw [relative_update h]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_credit]
  field_simp
  ring

theorem normalized_energy (h : score w L r z ≠ 0) :
    (∑ i : P, w i.val * (debit w L r z i - relative w L r z i / i.val)) ≤ L := by
  have he := (div_le_iff₀ (lt_of_le_of_ne (score_nonneg D r z) (Ne.symm h))).mpr (score_energy D h)
  simp_rw [← relative_coord D h, ← mul_div_assoc]
  rw [← sum_div]
  exact he

theorem sum_reciprocal : (∑ i : P, (1:ℝ) / i.val) ≤ C := by
  rw [← sum_subtype P (fun _ => Iff.rfl) (fun i => (1:ℝ) / i)]
  calc
    _ ≤ ∑ i ∈ P, rest i := by
      apply sum_le_sum
      intro i hi
      have h : (1:ℝ) < i := by exact_mod_cast (D.hp i hi).one_lt
      exact one_div_le_one_div_of_le (by linarith : (0:ℝ) < i - 1) (by linarith)
    _ = ∑ U ∈ P.image (fun p => ({p} : Finset ℕ)), ∏ j ∈ U, rest j := by
      rw [sum_image]
      · simp
      · intro _ _ _ _ h
        simpa using h
    _ ≤ ∑ U ∈ P.powerset, ∏ j ∈ U, rest j := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro U hU
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hU
        exact mem_powerset.mpr (singleton_subset_iff.mpr hp)
      · exact fun U hU _ => prod_nonneg fun j hj =>
          (rest_bounds (D.hp j (mem_powerset.mp hU hj))).1
    _ ≤ C := by rw [← prod_one_add]; exact D.prod

theorem total_debit (h : score w L r z ≠ 0) :
    (∑ i : P, w i.val * debit w L r z i) ≤ 2 * (L + A * (2*C*A) * C) := by
  have hA : 0 < A := by linarith [D.ha]
  have hC : 0 < C := by linarith [D.hc]
  have hL := D.hl
  have hu : (∑ i : P, w i.val * (relative w L r z i / i.val)) ≤ A * (2*C*A) * C := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_reciprocal D) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_div_assoc, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (D.hw i i.property).2 (relative_bounds D h i).2
        (relative_bounds D h i).1 hA.le) (Nat.cast_nonneg _)
  have he := normalized_energy D h
  simp_rw [mul_sub, sum_sub_distrib] at he
  linarith [show 0 ≤ A * (2*C*A) * C by positivity]

omit D in
theorem prod_lower {J : Finset ℤ} {d u : ℤ → ℝ}
    (hd : ∀ j ∈ J, 0 ≤ d j) (hu : ∀ j ∈ J, 0 ≤ u j)
    (hpos : ∀ j ∈ J, 0 ≤ 1 - d j + u j) :
    (1 - ∑ j ∈ J, d j) * (1 + ∑ j ∈ J, u j) ≤ ∏ j ∈ J, (1 - d j + u j) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    have hd' := fun j (hj : j ∈ J) => hd j (mem_insert_of_mem hj)
    have hu' := fun j (hj : j ∈ J) => hu j (mem_insert_of_mem hj)
    have hp' := fun j (hj : j ∈ J) => hpos j (mem_insert_of_mem hj)
    have hdi := hd i (mem_insert_self ..)
    have hui := hu i (mem_insert_self ..)
    have hpi := hpos i (mem_insert_self ..)
    have sd := sum_nonneg hd'
    have su := sum_nonneg hu'
    rw [sum_insert hi, sum_insert hi, prod_insert hi]
    by_cases hs : (∑ j ∈ J, d j) ≤ 1
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hd' hu' hp') hpi)
      have hm := mul_nonneg (mul_nonneg sd hdi) (add_nonneg zero_le_one su)
      have hn := mul_nonneg (mul_nonneg su hui) (sub_nonneg.mpr hs)
      linarith only [hm, hn, mul_nonneg hdi hui]
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans
        (mul_nonneg hpi (prod_nonneg hp'))

variable {J : Finset ℤ} {root : ℤ → Space P}

omit D in
def combined (w : ℕ → ℝ) (L : ℝ) (J : Finset ℤ) (root : ℤ → Space P) (z : Space P) : ℝ :=
  ∏ j ∈ J, score w L (root j) z

omit D in
theorem component_nonzero (h : combined w L J root z ≠ 0) :
    ∀ j ∈ J, score w L (root j) z ≠ 0 := by
  intro j hj hz
  exact h (prod_eq_zero hj hz)

theorem product_coord (h : combined w L J root z ≠ 0)
    (hX : 0 < X) (i : P) (hi : X ≤ (i.val : ℝ)) :
    coord P (combined w L J root) z i / combined w L J root z ≤
      ∑ j ∈ J, ((debit w L (root j) z i - relative w L (root j) z i / i.val)
        + ((J.card:ℝ) * (2*C*A) / X) * debit w L (root j) z i) := by
  let sd := ∑ j ∈ J, debit w L (root j) z i
  let sr := ∑ j ∈ J, relative w L (root j) z i
  let κ := (J.card:ℝ) * (2*C*A) / X
  let y := fun u : Fin i.val =>
    combined w L J root (Function.update z i u) / combined w L J root z
  have hp := hX.trans_le hi
  have h0 := component_nonzero h
  have hd : 0 ≤ sd := sum_nonneg fun j hj => debit_nonneg D (h0 j hj) i
  have hA : 0 < A := by linarith [D.ha]
  have hC : 0 < C := by linarith [D.hc]
  have hk : sr / i.val ≤ κ := by
    have hs : sr ≤ ∑ _j ∈ J, 2*C*A := sum_le_sum fun j hj => (relative_bounds D (h0 j hj) i).2
    rw [sum_const, nsmul_eq_mul] at hs
    exact (div_le_div_of_nonneg_right hs hp.le).trans (div_le_div_of_nonneg_left (by positivity) hX hi)
  have hprod (u : Fin i.val) :
      (1 - sd) * (1 + ∑ j ∈ J, credit w L (root j) z i u) ≤ y u := by
    have hy : y u = ∏ j ∈ J, (1 - debit w L (root j) z i + credit w L (root j) z i u) := by
      unfold y combined
      rw [← prod_div_distrib]
      exact prod_congr rfl fun j hj => relative_update (h0 j hj) i u
    rw [hy]
    refine prod_lower (fun j hj => debit_nonneg D (h0 j hj) i)
      (fun j hj => credit_nonneg D (h0 j hj) i u) ?_
    intro j hj
    rw [← relative_update (h0 j hj)]
    exact div_nonneg (score_nonneg D _ _) (score_nonneg D _ _)
  have hsum : (1 - sd) * ((i.val:ℝ) + sr) ≤ ∑ u, y u := by
    have hs := sum_le_sum (s := univ) fun u _ => hprod u
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sum_comm] at hs
    simp_rw [sum_credit] at hs
    exact hs
  rw [normalized_coord h, sum_add_distrib, sum_sub_distrib, ← sum_div J (fun j => relative w L (root j) z i), ← mul_sum]
  change 1 - 1 / (i.val:ℝ) * (∑ u, y u) ≤ sd - sr / i.val + κ * sd
  calc
    _ ≤ 1 - 1 / (i.val:ℝ) * ((1 - sd) * ((i.val:ℝ) + sr)) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hsum (by positivity)) _
    _ = sd - sr / i.val + (sr / i.val) * sd := by field_simp; ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hk hd)

theorem combined_energy {B : ℝ} (hX : 0 < X) (hPX : ∀ p ∈ P, X ≤ (p:ℝ))
    (hgap : (J.card:ℝ) * (L + ((J.card:ℝ) * (2*C*A) / X) * (2 * (L + A * (2*C*A) * C))) ≤ B / 2)
    (root : ℤ → Space P) (z : Space P) :
    combined w L J root z * (∑ i : P, w i.val * coord P (combined w L J root) z i) ≤
      (B / 2) * (combined w L J root z)^2 := by
  let F := combined w L J root
  by_cases h : combined w L J root z = 0
  · simp [h]
  have hn : 0 < F z := lt_of_le_of_ne
    (prod_nonneg fun _ _ => score_nonneg D _ _) (Ne.symm h)
  let κ := (J.card:ℝ) * (2*C*A) / X
  have hκ : 0 ≤ κ := by
    have hA : 0 < A := by linarith [D.ha]
    have hC : 0 < C := by linarith [D.hc]
    unfold κ
    positivity
  have hm : (∑ i : P, w i.val * coord P F z i) / F z ≤ B / 2 := by
    rw [sum_div]
    simp_rw [mul_div_assoc]
    refine le_trans (sum_le_sum (s := univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (product_coord D h hX i (hPX i i.property))
        (show 0 ≤ w i.val by linarith [(D.hw i i.property).1]))) ?_
    simp_rw [mul_sum]
    rw [sum_comm]
    refine le_trans ?_ hgap
    have eq : (J.card:ℝ) * (L + κ * (2 * (L + A * (2*C*A) * C))) =
        ∑ _j ∈ J, (L + κ * (2 * (L + A * (2*C*A) * C))) := by rw [sum_const,nsmul_eq_mul]
    refine le_trans ?_ eq.symm.le
    apply sum_le_sum
    intro j hj
    have he := component_nonzero h j hj
    simp_rw [mul_add, sum_add_distrib]
    refine add_le_add (normalized_energy D he) ?_
    change (∑ i : P, w i.val * (κ * debit w L (root j) z i)) ≤ _
    simp_rw [mul_left_comm (w _) κ, ← mul_sum]
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (total_debit D he) hκ
  have he := mul_le_mul_of_nonneg_left ((div_le_iff₀ hn).mp hm) hn.le
  exact he.trans_eq (by dsimp [F]; ring)

theorem combined_nonzero (hJP : J.card ≤ P.card) (root : ℤ → Space P) :
    ∃ z, combined w L J root z ≠ 0 := by
  have hcard : Fintype.card J ≤ Fintype.card P := by simpa using hJP
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  let r : P → Space P := Function.extend f (fun j : J => root j.val) (fun _ => root 0)
  let z : Space P := fun i => r i i
  refine ⟨z,prod_ne_zero_iff.mpr ?_⟩
  intro j hj
  let t : J := ⟨j,hj⟩
  have h : z (f t) = root j (f t) := by
    change r (f t) (f t) = _
    rw [show r (f t) = root t.val from
      f.injective.extend_apply (fun j : J => root j.val) (fun _ => root 0) t]
  have ha : 0 < A := by linarith [D.ha]
  exact ((one_div_pos.mpr ha).trans_le (score_lower D ⟨f t,h⟩)).ne'

omit D in
theorem start_nonneg (hL : 0 < L)
    (hl : 1 ≤ ∑ s ∈ P.powerset.erase ∅, L / ((∑ p ∈ s, w p) - L) / OMA32Rad2.phi s) :
    0 ≤ resolvent P w (-L) rest := by
  have h : L * resolvent P w (-L) rest =
      -1 + ∑ s ∈ P.powerset.erase ∅, L / ((∑ p ∈ s, w p) - L) / OMA32Rad2.phi s := by
    unfold resolvent
    rw [mul_sum, ← add_sum_erase _ _ (show ∅ ∈ P.powerset by simp)]
    congr 1
    · simp only [prod_empty, sum_empty, add_zero]
      field_simp
    · apply sum_congr rfl
      intro s _
      rw [prod_rest, add_comm (-L), ← sub_eq_add_neg]
      ring
  exact nonneg_of_mul_nonneg_right (by linarith) hL

end HitEnergy

open HitEnergy

theorem sieveEnergy {P : Finset ℕ} {J : Finset ℤ} (root : ℤ → Space P) {w : ℕ → ℝ}
    {A C L X B : ℝ} (hA : 1 ≤ A) (hC : 1 ≤ C) (hL : 0 < L) (hL' : L ≤ 1)
    (hX : 0 < X) (hP : ∀ p ∈ P, p.Prime) (hPX : ∀ p ∈ P, X ≤ (p:ℝ))
    (hw : ∀ p ∈ P, 2 ≤ w p ∧ w p ≤ A)
    (hc : (∑ s ∈ P.powerset, 1 / OMA32Rad2.phi s) ≤ C)
    (hl : 1 ≤ ∑ s ∈ P.powerset.erase ∅, L / ((∑ p ∈ s, w p) - L) / OMA32Rad2.phi s)
    (hJP : J.card ≤ P.card)
    (hgap : (J.card:ℝ) * (L + ((J.card:ℝ) * (2*C*A) / X) * (2 * (L + A * (2*C*A) * C))) ≤ B / 2) :
    ∃ F : Space P → ℝ, (∃ z, F z ≠ 0) ∧
      (∀ z, F z ≠ 0 → ∀ j ∈ J, ∃ p : P, z p = root j p) ∧
      (∀ z, F z * (∑ p : P, w p.val * coord P F z p) ≤ (B / 2) * (F z)^2) := by
  have D : HitEnergy.Data P w A C L :=
    ⟨hA,hC,hL,hL',hP,hw,(prod_rest_add P).trans_le hc, start_nonneg hL hl⟩
  exact ⟨combined w L J root, combined_nonzero D hJP root,
    fun _ h j hj => score_hit (component_nonzero h j hj),
    combined_energy D hX hPX hgap root⟩
end Gn

end
end

section

/-!
A fixed finite collection of prime bands suffices for every sufficiently
large parameter. The weight of each band is computed through differences
of two Mertens products. The lower bound for the sum with a reciprocal
cost follows from Cauchy–Schwarz on each of those differences.
-/

open Filter Finset OMA32Rad2 Real

namespace Gn
noncomputable section

def cost (x p : ℕ) : ℝ := Real.log p / Real.log x

namespace Bands

def primes (x u : ℕ) := (x ^ u).primesLE \ (x ^ 6).primesLE

def mass (P : Finset ℕ) := ∑ s ∈ P.powerset, 1 / phi s

def weight (x : ℕ) (s : Finset ℕ) := ∑ p ∈ s, cost x p

def reward (x : ℕ) (L : ℝ) (s : Finset ℕ) := L / (weight x s - L) / phi s

def total (x : ℕ) (L : ℝ) (P : Finset ℕ) := ∑ s ∈ P.powerset.erase ∅, reward x L s

variable {x u v p : ℕ} {s P T : Finset ℕ} {a b L : ℝ}

theorem mem_primes (hp : p ∈ primes x u) : p.Prime ∧ x^6 < p ∧ p ≤ x^u := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
  obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp h1
  exact ⟨hp', lt_of_not_ge fun h => h2 (Nat.mem_primesLE.mpr ⟨h,hp'⟩), hle⟩

theorem prime_only (x u : ℕ) : ∀ p ∈ primes x u, p.Prime :=
  fun _ hp => (mem_primes hp).1

theorem mono (hx : 1 ≤ x) (huv : u ≤ v) : primes x u ⊆ primes x v := by
  intro p hp
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
  exact mem_sdiff.mpr ⟨Nat.primesLE_mono (Nat.pow_le_pow_right hx huv) h1,h2⟩

theorem cost_bounds (hx : 2 ≤ x) (hp : p ∈ primes x u) :
    2 ≤ cost x p ∧ cost x p ≤ u := by
  obtain ⟨hpr,hlo,hhi⟩ := mem_primes hp
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  have hx0 : (0:ℝ) < x := by linarith
  have hl := Real.log_pos hx'
  unfold cost
  rw [le_div_iff₀ hl,div_le_iff₀ hl]
  constructor
  · have hh := Real.log_le_log (show 0 < (x:ℝ)^6 by positivity)
      (by exact_mod_cast hlo.le : (x:ℝ)^6 ≤ p)
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith
  · rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hhi)

theorem cost_nonnegative (x p : ℕ) : 0 ≤ cost x p :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

theorem weight_nonnegative (x : ℕ) (s : Finset ℕ) : 0 ≤ weight x s :=
  sum_nonneg fun p _ => cost_nonnegative x p

theorem weight_two (hx : 2 ≤ x) (hs : s ∈ (primes x u).powerset.erase ∅) :
    2 ≤ weight x s := by
  obtain ⟨hne,ht⟩ := mem_erase.mp hs
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hne
  exact (cost_bounds hx (mem_powerset.mp ht hp)).1.trans
    (single_le_sum (f := cost x) (fun q _ => cost_nonnegative x q) hp)

theorem phi_positive (hP : ∀ p ∈ P, p.Prime) (hs : s ∈ P.powerset) : 0 < phi s :=
  phi_pos fun p hp => hP p (mem_powerset.mp hs hp)

theorem mass_nonnegative (hP : ∀ p ∈ P, p.Prime) : 0 ≤ mass P :=
  sum_nonneg fun _ hs => one_div_nonneg.mpr (phi_positive hP hs).le

theorem mass_product (P : Finset ℕ) :
    mass P = ∏ p ∈ P, (1 + 1 / ((p:ℝ)-1)) := by
  rw [prod_one_add,mass]
  exact sum_congr rfl fun _ _ => by simp [phi,one_div,prod_inv_distrib]

theorem mass_mul (hx : 1 ≤ x) (hu : 6 ≤ u) :
    mass (primes x u) * (∏ p ∈ (x^6).primesLE, (1 - 1 / (p:ℝ))⁻¹) =
      ∏ p ∈ (x^u).primesLE, (1 - 1 / (p:ℝ))⁻¹ := by
  rw [mass,sum_powerset_inv_phi _ (prime_only x u)]
  exact prod_sdiff (Nat.primesLE_mono (Nat.pow_le_pow_right hx hu))

theorem mass_bounds :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N : ℕ, 4 ≤ N ∧ ∀ x u : ℕ, N ≤ x → 6 ≤ u →
      a * u ≤ mass (primes x u) ∧ mass (primes x u) ≤ b * u := by
  obtain ⟨c,d,hc,hd,N,_,h⟩ := exists_mertens_prod_bounds
  refine ⟨c/(6*d),d/(6*c),by positivity,by positivity,max 4 N,le_max_left ..,?_⟩
  intro x u hx hu
  obtain ⟨hx4,hxN⟩ := max_le_iff.mp hx
  have hx1 : 1 ≤ x := by omega
  have hl : 0 < log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have h6 := h (x^6) (hxN.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _))
  have hh := h (x^u) (hxN.trans (Nat.le_self_pow (by omega : u ≠ 0) _))
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h6
  rw [Nat.cast_pow, Real.log_pow, ← mass_mul hx1 hu] at hh
  have hm := mass_nonnegative (prime_only x u)
  constructor
  · calc
      _ = (c * (u * log x)) / (d * (6 * log x)) := by field_simp
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr
        (hh.1.trans (mul_le_mul_of_nonneg_left h6.2 hm))
  · calc
      _ ≤ (d * (u * log x)) / (c * (6 * log x)) :=
        (le_div_iff₀ (by positivity)).mpr
          ((mul_le_mul_of_nonneg_left h6.1 hm).trans hh.2)
      _ = _ := by field_simp

theorem first_identity (x : ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ s ∈ P.powerset, weight x s / phi s) =
      mass P * ∑ p ∈ P, cost x p / p := by
  have split : ∀ s ∈ P.powerset, weight x s / phi s =
      ∑ p ∈ P, if p ∈ s then cost x p * (1 / phi s) else 0 := by
    intro s hs
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_powerset.mp hs),← sum_mul,
      weight, mul_one_div]
  rw [sum_congr rfl split, sum_comm, mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [← sum_filter,← mul_sum,sum_powerset_filter_mem_inv_phi P hP hp]
  unfold mass
  ring

theorem first_upper (hx : 4 ≤ x) (hu : 6 ≤ u) :
    (∑ p ∈ primes x u, cost x p / p) ≤ 2 * u := by
  have hx1 : 1 ≤ x := by omega
  have hl : 0 < log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hxu : 4 ≤ x^u := hx.trans (Nat.le_self_pow (by omega) _)
  have hm := mertens_first_upper_explicit (x^u) (by omega)
  have hl4 := Real.log_le_log (by norm_num : (0:ℝ)<4) (by exact_mod_cast hxu : (4:ℝ) ≤ (x^u:ℕ))
  rw [Nat.cast_pow, Real.log_pow] at hm hl4
  calc
    _ = (∑ p ∈ primes x u, log p / p) / log x := by
      rw [sum_div]
      exact sum_congr rfl fun _ _ => by unfold cost; ring
    _ ≤ (∑ p ∈ (x^u).primesLE, log p / p) / log x := by
      apply div_le_div_of_nonneg_right _ hl.le
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
    _ ≤ _ := (div_le_iff₀ hl).mpr (by linarith)

theorem first_moment (hx : 4 ≤ x) (hu : 6 ≤ u) (hb : mass (primes x u) ≤ b*u) :
    (∑ s ∈ (primes x u).powerset, weight x s / phi s) ≤ 2*b*(u:ℝ)^2 := by
  rw [first_identity x (prime_only x u)]
  calc
    _ ≤ mass (primes x u) * (2 * u) :=
      mul_le_mul_of_nonneg_left (first_upper hx hu) (mass_nonnegative (prime_only x u))
    _ ≤ (b*u) * (2*u) := by gcongr
    _ = _ := by ring

theorem exp_moment (hP : ∀ p ∈ P, p.Prime) :
    (∑ s ∈ P.powerset, exp (s.card:ℝ) / phi s) ≤ (mass P)^3 := by
  have hp (p : ℕ) (h : p ∈ P) : 0 < (p:ℝ)-1 :=
    sub_pos.mpr (by exact_mod_cast (hP p h).one_lt)
  calc
    _ = ∏ p ∈ P, (1 + exp 1 / ((p:ℝ)-1)) := by
      rw [prod_one_add]
      apply sum_congr rfl
      intro s hs
      rw [prod_div_distrib,← Real.exp_sum]
      simp [phi]
    _ ≤ _ := by
      rw [mass_product,← prod_pow]
      apply prod_le_prod₀
      · intro p h
        have := hp p h
        positivity
      · intro p h
        let z := 1 / ((p:ℝ)-1)
        have hz : 0 < z := one_div_pos.mpr (hp p h)
        rw [show exp 1 / ((p:ℝ)-1) = exp 1 * z by unfold z; ring]
        change 1 + exp 1 * z ≤ (1+z)^3
        nlinarith only [sq_nonneg z,pow_nonneg hz.le 3,
          mul_le_mul_of_nonneg_right exp_one_lt_three.le hz.le]

theorem weight_sq (hx : 2 ≤ x) (hs : s ∈ (primes x u).powerset) :
    weight x s ^ 2 ≤ 4 * (u:ℝ)^2 * exp s.card := by
  have h : weight x s ≤ s.card * (u:ℝ) := by
    calc
      _ ≤ ∑ _p ∈ s, (u:ℝ) :=
        sum_le_sum fun p hp => (cost_bounds hx (mem_powerset.mp hs hp)).2
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have h' : (s.card:ℝ) ≤ 2 * exp (s.card/2) := by
    linarith [Real.add_one_le_exp (s.card / 2)]
  calc
    _ ≤ (s.card * (u:ℝ))^2 := pow_le_pow_left₀ (weight_nonnegative _ _) h 2
    _ ≤ (2 * exp (s.card/2) * (u:ℝ))^2 := by gcongr
    _ = _ := by
      rw [mul_pow,mul_pow,sq (exp _),← Real.exp_add, add_halves]
      ring

theorem second_moment (hx : 2 ≤ x) (u : ℕ) :
    (∑ s ∈ (primes x u).powerset, weight x s ^ 2 / phi s) ≤
      4 * (u:ℝ)^2 * (mass (primes x u))^3 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_moment (prime_only x u))
    (by positivity : 0 ≤ 4 * (u:ℝ)^2))
  rw [mul_sum]
  apply sum_le_sum
  intro s hs
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (weight_sq hx hs) (phi_positive (prime_only x u) hs).le

theorem card_lower (hx : 2 ≤ x) (h : 3 ≤ mass (primes x u)) : x ≤ (primes x u).card := by
  have hx0 : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hp (p : ℕ) (h : p ∈ primes x u) : (x:ℝ) ≤ p-1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (Nat.le_self_pow (by decide : 6 ≠ 0) x).trans_lt (mem_primes h).2.1
  have hmass : mass (primes x u) ≤ exp ((primes x u).card / (x:ℝ)) := by
    rw [mass_product]
    calc
      _ ≤ ∏ _p ∈ primes x u, exp (1 / (x:ℝ)) := by
        apply prod_le_prod₀
        · intro p h
          have := hx0.trans_le (hp p h)
          positivity
        · intro p h
          rw [add_comm]
          exact (add_le_add_left (one_div_le_one_div_of_le hx0 (hp p h)) _).trans
            (Real.add_one_le_exp _)
      _ = _ := by rw [← Real.exp_sum,sum_const,nsmul_eq_mul,mul_one_div]
  have hg := exp_one_lt_three.trans_le (h.trans hmass)
  rw [Real.exp_lt_exp, lt_div_iff₀ hx0, one_mul] at hg
  exact_mod_cast hg.le

theorem award_nonneg (hx : 2 ≤ x) (hL : 0 < L) (hL' : L ≤ 1)
    (hs : s ∈ (primes x u).powerset.erase ∅) : 0 ≤ reward x L s := by
  have hphi := phi_positive (prime_only x u) (mem_of_mem_erase hs)
  have hd : 0 < weight x s - L := by linarith [weight_two hx hs]
  unfold reward
  positivity

theorem cauchy (hx : 2 ≤ x) (hL : 0 < L) (hL' : L ≤ 1)
    (E : Finset (Finset ℕ)) (hE : E ⊆ (primes x u).powerset.erase ∅) :
    (∑ s ∈ E, 1 / phi s)^2 ≤
      (∑ s ∈ E, reward x L s) * ((∑ s ∈ E, weight x s / phi s) / L) := by
  rw [sum_div]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul E
    (fun s hs => award_nonneg hx hL hL' (hE hs)) ?_ ?_
  · intro s hs
    exact div_nonneg (div_nonneg (weight_nonnegative _ _)
      (phi_positive (prime_only x u) (mem_of_mem_erase (hE hs))).le) hL.le
  · intro s hs
    have hd : 0 < weight x s - L := by linarith [weight_two hx (hE hs)]
    have hphi := phi_positive (prime_only x u) (mem_of_mem_erase (hE hs))
    unfold reward
    field_simp
    linarith

theorem band_step (hx : 4 ≤ x) (huv : u ≤ v) (hv : 6 ≤ v)
    (hL : 0 < L) (hL' : L ≤ 1) (ha : 0 < a) (hb : 0 < b)
    (hupp : mass (primes x u) ≤ b*u)
    (hlow : a*v ≤ mass (primes x v))
    (hvup : mass (primes x v) ≤ b*v)
    (hgap : 2*b*u ≤ a*v) :
    total x L (primes x u) + (L*a^2)/(8*b) ≤ total x L (primes x v) := by
  let S := (primes x u).powerset
  let T := (primes x v).powerset
  let E := T \ S
  have hx2 : 2 ≤ x := by omega
  have hsub : S ⊆ T := powerset_mono.mpr (mono (by omega) huv)
  have heq : T.erase ∅ \ S.erase ∅ = E := by
    have hem : ∅ ∈ S := mem_powerset.mpr (empty_subset _)
    ext s
    by_cases hs : s = ∅ <;> simp [E, hs, hem]
  have hE : E ⊆ (primes x v).powerset.erase ∅ := by
    rw [← heq]
    exact sdiff_subset
  have hmass : (a*v)/2 ≤ ∑ s ∈ E, 1 / phi s := by
    have hsum : (∑ s ∈ E, 1 / phi s) + mass (primes x u) = mass (primes x v) :=
      sum_sdiff hsub
    linarith
  have hmoment : (∑ s ∈ E, weight x s / phi s) ≤ 2*b*(v:ℝ)^2 := by
    exact (sum_le_sum_of_subset_of_nonneg (sdiff_subset : E ⊆ T)
      (fun s hs _ => div_nonneg (weight_nonnegative x s)
        (phi_positive (prime_only x v) hs).le)).trans (first_moment hx hv hvup)
  have hsum : (∑ s ∈ E, reward x L s) + total x L (primes x u) =
      total x L (primes x v) := by
    rw [← heq]
    exact sum_sdiff (erase_subset_erase ∅ hsub)
  have hnonneg : 0 ≤ ∑ s ∈ E, reward x L s :=
    sum_nonneg fun s hs => award_nonneg hx2 hL hL' (hE hs)
  have hmain : ((a*v)/2)^2 ≤ (∑ s ∈ E, reward x L s) * (2*b*(v:ℝ)^2 / L) :=
    (pow_le_pow_left₀ (by positivity) hmass 2).trans ((cauchy hx2 hL hL' E hE).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmoment hL.le) hnonneg))
  rw [← hsum, add_comm _ (total _ _ _)]
  apply add_le_add_right
  have hv' : 0 < (v:ℝ) := by exact_mod_cast (by omega : 0 < v)
  apply le_of_mul_le_mul_right _ (show 0 < 2*b*(v:ℝ)^2/L by positivity)
  exact le_trans (le_of_eq (by field_simp; ring)) hmain

theorem iterate_bands (hL : 0 < L) (hL' : L ≤ 1) (ha : 0 < a) (hb : 0 < b)
    {N : ℕ} (hN : 4 ≤ N)
    (hmass : ∀ x u : ℕ, N ≤ x → 6 ≤ u →
      a * u ≤ mass (primes x u) ∧ mass (primes x u) ≤ b * u)
    (n : ℕ) :
    ∃ u : ℕ, 6 ≤ u ∧ 3 ≤ a * u ∧ ∀ x : ℕ, N ≤ x →
      n * ((L*a^2)/(8*b)) ≤ total x L (primes x u) := by
  induction n with
  | zero =>
    obtain ⟨u,hu⟩ := exists_nat_ge (3/a)
    refine ⟨max 6 u,le_max_left ..,?_,?_⟩
    · rw [mul_comm, ← div_le_iff₀ ha]
      exact hu.trans (Nat.cast_le.mpr (le_max_right ..))
    · intro x hx
      rw [Nat.cast_zero,zero_mul]
      exact sum_nonneg fun _ hs => award_nonneg (by omega) hL hL' hs
  | succ n ih =>
    obtain ⟨u,hu,hu',hi⟩ := ih
    obtain ⟨w,hw⟩ := exists_nat_ge (2*b*u/a)
    let v := max u w
    have huv : u ≤ v := le_max_left _ _
    have hv := hu.trans huv
    have hgap : 2*b*u ≤ a*v := by
      rw [mul_comm a,← div_le_iff₀ ha]
      exact hw.trans (Nat.cast_le.mpr (le_max_right ..))
    refine ⟨v,hv,hu'.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr huv) ha.le),?_⟩
    intro x hx
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add_left (hi x hx) _).trans
      (band_step (by omega) huv hv hL hL' ha hb (hmass x u hx hu).2
        (hmass x v hx hv).1 (hmass x v hx hv).2 hgap)

end Bands

open Bands in
theorem bands (L : ℝ) (hL : 0 < L) (hL' : L ≤ 1) :
    ∃ A C : ℝ, 1 ≤ A ∧ 1 ≤ C ∧ ∀ᶠ x : ℕ in atTop, ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime) ∧ (∀ p ∈ P, x^6 < p) ∧
      (∀ p ∈ P, 2 ≤ cost x p ∧ cost x p ≤ A) ∧
      (∑ s ∈ P.powerset, 1 / OMA32Rad2.phi s) ≤ C ∧
      (1 ≤ ∑ s ∈ P.powerset.erase ∅, L / ((∑ p ∈ s, cost x p) - L) / OMA32Rad2.phi s) ∧
      (∑ s ∈ P.powerset, (∑ p ∈ s, cost x p)^2 / OMA32Rad2.phi s) ≤ C ∧ x ≤ P.card := by
  obtain ⟨a,b,ha,hb,N,hN,hmass⟩ := mass_bounds
  have hc : 0 < (L*a^2)/(8*b) := by positivity
  obtain ⟨n,hn⟩ := exists_nat_ge (1 / ((L*a^2)/(8*b)))
  obtain ⟨u,hu,hu',hlow⟩ := iterate_bands hL hL' ha hb hN hmass n
  let C := max 1 (max (b*u) (4 * (u:ℝ)^2 * (b*u)^3))
  refine ⟨u,C,by exact_mod_cast (show 1 ≤ u by omega),le_max_left ..,?_⟩
  filter_upwards [eventually_ge_atTop N] with x hx
  have hx2 : 2 ≤ x := by omega
  have hm := hmass x u hx hu
  refine ⟨primes x u, prime_only x u, fun _ hp => (mem_primes hp).2.1,
    fun _ hp => cost_bounds hx2 hp, hm.2.trans ((le_max_left ..).trans (le_max_right ..)),
    ((div_le_iff₀ hc).mp hn).trans (hlow x hx),?_,card_lower hx2 (hu'.trans hm.1)⟩
  apply (second_moment hx2 u).trans
  apply le_trans _ ((le_max_right ..).trans (le_max_right ..))
  have := mass_nonnegative (prime_only x u)
  gcongr
  exact hm.2

end
end Gn

end
