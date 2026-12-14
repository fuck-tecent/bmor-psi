import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.WindowSize

/-!
Sandwich an arbitrary interval by cyclic moving averages and compare the
corresponding multiplicative convolutions. Taking the mean of the difference
over unit classes costs only the change in mass divided by q-1.
-/

noncomputable section
open Finset Filter Dwork.Tau

namespace Dwork.FKM

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem smoothArc_eq_one (t : ZMod q) {L J B j : ℕ} (hL : L ≤ q) (hB : 0 < B)
    (lo : J * B ≤ j) (hi : j < L) :
    smoothArc t L J B (t + j) = 1 := by
  induction J generalizing j with
  | zero =>
    change arc t L (t + j) = 1
    simp [arc, ZMod.val_natCast_of_lt (hi.trans_le hL), hi]
  | succ J ih =>
    rw [smoothArc_succ, shiftAvg]
    rw [Nat.succ_mul] at lo
    have he : ∀ i ∈ range B, smoothArc t L J B (t + j - i) = 1 := by
      intro i hi'
      have := mem_range.mp hi'
      rw [add_sub_assoc, ← Nat.cast_sub (by omega : i ≤ j)]
      exact ih (by omega) (by omega)
    rw [sum_congr rfl he]
    simp [ne_of_gt hB]

private lemma upper_arc (t : ZMod q) {L J B : ℕ} (hL : L + J * B ≤ q) (hB : 0 < B) :
    arc t L ≤ smoothArc (t - (↑(J * B) : ZMod q)) (L + J * B) J B := by
  intro x
  unfold arc
  split
  next hx =>
    have e : x = (t - (↑(J * B) : ZMod q)) + (↑(J * B + (x - t).val) : ZMod q) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
      abel
    exact le_of_eq ((congrArg (smoothArc (t - (↑(J * B) : ZMod q)) (L + J * B) J B) e).trans
      (smoothArc_eq_one (J := J) (j := J * B + (x - t).val) _ hL hB (by omega) (by omega))).symm
  next => exact smoothArc_nonneg _ _ _ _ _

private lemma lower_arc (t : ZMod q) {L J B : ℕ} (hL : L ≤ q) :
    smoothArc t (L - J * B) J B ≤ arc t L := by
  intro x
  by_cases he : smoothArc t (L - J * B) J B x = 0
  · rw [he]
    unfold arc
    split <;> norm_num
  have hlo : J * B ≤ L := by
    by_contra! h
    have hz : ∀ J : ℕ, ∀ x, smoothArc t 0 J B x = 0 := by
      intro J
      induction J with
      | zero =>
        intro x
        change arc t 0 x = 0
        simp [arc]
      | succ J ih =>
        intro x
        rw [smoothArc_succ, shiftAvg]
        simp [ih]
    rw [Nat.sub_eq_zero_of_le h.le, hz] at he
    exact he rfl
  obtain ⟨j, hj, rfl⟩ := smoothArc_support he
  rw [Nat.sub_add_cancel hlo] at hj
  rw [arc, add_sub_cancel_left, ZMod.val_natCast_of_lt (hj.trans_le hL)]
  simp only [hj, ↓reduceIte]
  exact smoothArc_le_one _ _ _ _ _

private def raw (u U : ℕ) : ZMod q → ℝ :=
  arc (↑(u + 1 : ℕ)) (U - u)

omit [NeZero q] in
private lemma raw_nonneg (u U : ℕ) (x : ZMod q) : 0 ≤ raw u U x := by
  unfold raw arc
  split <;> norm_num

private structure Envelope (X q u U : ℕ) [NeZero q] where
  l : ZMod q → ℝ
  r : ZMod q → ℝ
  hl : IsWindow X U l
  hr : IsWindow X U r
  lower : l ≤ raw u U
  upper : raw u U ≤ r
  mass : ∑ x : ZMod q, r x ≤ 2 * (U : ℝ)
  gap : (∑ x : ZMod q, r x) - (∑ x : ZMod q, l x) ≤
    2000 * (U : ℝ) * (X : ℝ) ^ (-(1 / 10000 : ℝ))


private def enclose {X U u : ℕ} (h : WindowSize X q U) (hu : u < U) :
    Envelope X q u U := by
  let S := 1000 * width X U
  let t : ZMod q := ↑(u + 1 : ℕ)
  have ht : S ≤ U := h.total
  have hq := h.short
  have hlo : U - u - S ≤ q := by omega
  have hhi : U - u + S ≤ q := by omega
  refine ⟨smoothArc t (U - u - S) 1000 (width X U),
    smoothArc (t - (S : ZMod q)) (U - u + S) 1000 (width X U), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(u : ℤ) + 1, U - u - S, by rw [abs_le]; omega, by omega, ?_⟩
    rw [Int.cast_add, Int.cast_one, Int.cast_natCast]
    simp only [t, Nat.cast_add, Nat.cast_one]
  · refine ⟨(u : ℤ) + 1 - S, U - u + S, by rw [abs_le]; omega, by omega, ?_⟩
    rw [Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_natCast, Int.cast_natCast]
    simp only [t, Nat.cast_add, Nat.cast_one]
  · exact lower_arc t (J := 1000) (B := width X U) (L := U - u) (by omega)
  · exact upper_arc t hhi h.pos
  · rw [sum_smoothArc _ _ _ _ hhi h.pos]
    exact_mod_cast (show U - u + S ≤ 2 * U by omega)
  · rw [sum_smoothArc _ _ _ _ hhi h.pos, sum_smoothArc _ _ _ _ hlo h.pos]
    have hg : ((U - u + S : ℕ) : ℝ) ≤
        ((U - u - S : ℕ) : ℝ) + 2000 * (width X U : ℝ) := by
      exact_mod_cast (show U - u + S ≤ U - u - S + 2000 * width X U by
        unfold S; omega)
    linarith [h.hi]

private lemma sum_raw_mul {u U : ℕ} (hu : u < U) (hU : U < q) (F : ZMod q → ℝ) :
    ∑ x : ZMod q, raw u U x * F x = ∑ i ∈ Ioc u U, F i := by
  simp only [raw, arc, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine sum_nbij' (fun x : ZMod q => u + 1 + (x - ↑(u + 1 : ℕ)).val)
    (fun i : ℕ => (i : ZMod q)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have := (mem_filter.mp hx).2
    exact mem_Ioc.mpr (by omega)
  · intro i hi
    obtain ⟨hu',hi'⟩ := mem_Ioc.mp hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← Nat.cast_sub (by omega : u + 1 ≤ i), ZMod.val_natCast_of_lt (by omega : i - (u + 1) < q)]
    omega
  · intro x _
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    abel
  · intro i hi
    obtain ⟨hu',hi'⟩ := mem_Ioc.mp hi
    rw [← Nat.cast_sub (by omega : u + 1 ≤ i), ZMod.val_natCast_of_lt (by omega : i - (u + 1) < q)]
    omega
  · intro x _
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    congr 1
    abel

private lemma smoothN_raw {u U v V w W : ℕ} (hu : u < U) (hv : v < V) (hw : w < W)
    (hu' : U < q) (hv' : V < q) (hw' : W < q) (a : ℕ) :
    smoothN (q := q) a (raw u U) (raw v V) (raw w W) =
      N q a (Ioc u U) (Ioc v V) (Ioc w W) := by
  let F (x y z : ZMod q) : ℝ := if x * y * z = (a : ZMod q) then 1 else 0
  calc
    _ = ∑ x : ZMod q, raw u U x *
          (∑ y : ZMod q, raw v V y * (∑ z : ZMod q, raw w W z * F x y z)) := by
      simp only [smoothN, mul_sum, F, mul_ite, mul_one, mul_zero, mul_assoc]
    _ = _ := by
      simp_rw [sum_raw_mul hu hu', sum_raw_mul hv hv', sum_raw_mul hw hw']
      simp only [F, N, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, Nat.ModEq]

private lemma smoothN_mono (a : ℕ) {f f' g g' h h' : ZMod q → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (h1 : f ≤ f') (h2 : g ≤ g') (h3 : h ≤ h') :
    smoothN a f g h ≤ smoothN a f' g' h' := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  split
  · exact mul_le_mul (mul_le_mul (h1 x) (h2 y) (hg y) ((hf x).trans (h1 x)))
      (h3 z) (hh z) (mul_nonneg ((hf x).trans (h1 x)) ((hg y).trans (h2 y)))
  · exact le_rfl

theorem smoothN_sum (f g h : ZMod q → ℝ) :
    ∑ c : ZMod q, smoothN c.val f g h =
      (∑ x, f x) * (∑ y, g y) * (∑ z, h z) := by
  unfold smoothN
  rw [sum_comm, sum_mul, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, mul_sum (f := g), sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [ZMod.natCast_zmod_val, sum_ite_eq, mem_univ, ↓reduceIte]

private lemma mass_gap {X u U v V w W : ℕ}
    (I : Envelope X q u U) (J : Envelope X q v V) (K : Envelope X q w W)
    (hX : U * V * W ≤ X) :
    (∑ c : ZMod q, (smoothN c.val I.r J.r K.r - smoothN c.val I.l J.l K.l)) ≤
      24000 * (X : ℝ) * (X : ℝ) ^ (-(1 / 10000 : ℝ)) := by
  have hU : ∑ x, I.l x ≤ 2 * (U : ℝ) :=
    (sum_le_sum fun x _ => I.lower x |>.trans (I.upper x)).trans I.mass
  have hV : ∑ y, J.l y ≤ 2 * (V : ℝ) :=
    (sum_le_sum fun y _ => J.lower y |>.trans (J.upper y)).trans J.mass
  have ip := sum_nonneg (s := univ) fun x _ => I.hl.nonneg x
  have jp := sum_nonneg (s := univ) fun x _ => J.hl.nonneg x
  have jr := sum_nonneg (s := univ) fun x _ => J.hr.nonneg x
  have kr := sum_nonneg (s := univ) fun x _ => K.hr.nonneg x
  have ig := sum_le_sum (s := univ) fun x _ => (I.lower x).trans (I.upper x)
  have jg := sum_le_sum (s := univ) fun x _ => (J.lower x).trans (J.upper x)
  have kg := sum_le_sum (s := univ) fun x _ => (K.lower x).trans (K.upper x)
  have e : (U : ℝ) * V * W ≤ X := by exact_mod_cast hX
  let D := (X : ℝ) ^ (-(1 / 10000 : ℝ))
  rw [sum_sub_distrib, smoothN_sum, smoothN_sum]
  calc
    _ = ((∑ x, I.r x) - (∑ x, I.l x)) * (∑ y, J.r y) * (∑ z, K.r z) +
      (∑ x, I.l x) * ((∑ y, J.r y) - (∑ y, J.l y)) * (∑ z, K.r z) +
      (∑ x, I.l x) * (∑ y, J.l y) * ((∑ z, K.r z) - (∑ z, K.l z)) := by ring
    _ ≤ 2000 * U * D * (2 * V) * (2 * W) +
      (2 * U : ℝ) * (2000 * V * D) * (2 * W) + (2 * U : ℝ) * (2 * V) * (2000 * W * D) := by
      have := I.gap
      have := J.gap
      have := K.gap
      have := J.mass
      have := K.mass
      dsimp [D]
      gcongr
    _ = 24000 * ((U : ℝ) * V * W) * D := by ring
    _ ≤ _ := by dsimp [D]; gcongr


private lemma compare_mean {D A R : ℝ} (hp : q.Prime)
    (gap : ZMod q → ℝ) (hn : ∀ c, 0 ≤ gap c) (hr : (∑ c, gap c) ≤ R)
    (hb : ∀ c : ZMod q, c.val.Coprime q → D ≤ A + gap c) :
    D ≤ A + 2 * R / (q : ℝ) := by
  let S := (univ : Finset (ZMod q)).erase 0
  have hc : (q : ℝ) ≤ 2 * (S.card : ℝ) := by
    have hq := hp.two_le
    have he : S.card = q - 1 := by
      rw [show S = univ.erase 0 from rfl, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    exact_mod_cast (show q ≤ 2 * S.card by omega)
  have hh : (S.card : ℝ) * (D - A) ≤ R := by
    calc
      _ = ∑ _c ∈ S, (D - A) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ S, gap c := by
        refine sum_le_sum fun c hc' => ?_
        have hcop : c.val.Coprime q := by
          rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
          intro hd
          apply (mem_erase.mp hc').1
          rw [← ZMod.natCast_zmod_val c, ZMod.natCast_eq_zero_iff]
          exact hd
        linarith [hb c hcop]
      _ ≤ ∑ c, gap c := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun c _ _ => hn c)
      _ ≤ R := hr
  have hr0 : 0 ≤ R := (sum_nonneg fun i _ => hn i).trans hr
  rw [← sub_le_iff_le_add', le_div_iff₀ (by exact_mod_cast hp.pos : (0 : ℝ) < q)]
  rcases le_total (D - A) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)).trans (by positivity)
  linarith [mul_le_mul_of_nonneg_left hc h]

private lemma enclose_compare {X u U v V w W : ℕ}
    (I : Envelope X q u U) (J : Envelope X q v V) (K : Envelope X q w W)
    (hp : q.Prime) (hX : U * V * W ≤ X) {A : ℝ}
    (hb : ∀ f g h : ZMod q → ℝ, IsWindow X U f → IsWindow X V g → IsWindow X W h →
      ∀ a b : ℕ, a.Coprime q → b.Coprime q → |smoothN a f g h - smoothN b f g h| ≤ A)
    (a b : ℕ) (ha : a.Coprime q) (hb' : b.Coprime q) :
    smoothN (q := q) a (raw u U) (raw v V) (raw w W) -
      smoothN (q := q) b (raw u U) (raw v V) (raw w W) ≤
      2 * A + 2 * (24000 * (X : ℝ) * (X : ℝ) ^ (-(1 / 10000 : ℝ))) / q := by
  apply compare_mean hp _ _ (mass_gap I J K hX)
  · intro c hc
    have h1 := (le_abs_self _).trans (hb _ _ _ I.hr J.hr K.hr a c.val ha hc)
    have h2 := (le_abs_self _).trans (hb _ _ _ I.hl J.hl K.hl c.val b hc hb')
    have h3 := smoothN_mono a (raw_nonneg u U) (raw_nonneg v V) (raw_nonneg w W)
      I.upper J.upper K.upper
    have h4 := smoothN_mono b I.hl.nonneg J.hl.nonneg K.hl.nonneg I.lower J.lower K.lower
    linarith only [h1, h2, h3, h4]
  · intro c
    exact sub_nonneg.mpr (smoothN_mono c.val I.hl.nonneg J.hl.nonneg K.hl.nonneg
      (I.lower.trans I.upper) (J.lower.trans J.upper) (K.lower.trans K.upper))

theorem hardBox_of_smoothBox (h : SmoothBox) : HardBox := by
  obtain ⟨C,hC,hbox⟩ := h
  refine ⟨2 * C + 48000, by positivity, ?_⟩
  filter_upwards [hbox, eventually_windowSizes] with X hx hwins
  intro q u U v V w W hR hu hv hw a b ha hb
  have : NeZero q := ⟨hR.prime.ne_zero⟩
  obtain ⟨hu',hv',hw'⟩ := hwins hR
  have eq := smoothN_raw (q := q) hu hv hw (by have := hu'.short; omega)
    (by have := hv'.short; omega) (by have := hw'.short; omega)
  rw [← eq, ← eq]
  have h := enclose_compare (enclose hu' hu) (enclose hv' hv) (enclose hw' hw)
    hR.prime hR.vol (hx q U V W hR)
  have hX : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by have := hR.x; omega)
  refine (abs_sub_le_iff.mpr ⟨h a b ha hb, h b a hb ha⟩).trans ?_
  calc
    _ ≤ 2 * (C * ((X : ℝ) / q) * (X : ℝ) ^ (-(1 / 100000 : ℝ))) +
        2 * (24000 * (X : ℝ) * (X : ℝ) ^ (-(1 / 100000 : ℝ))) / q := by
      gcongr
      norm_num
    _ = _ := by ring

end Dwork.FKM
