import Mathlib

namespace Conjectures.Erdos.P1101

open Filter
open scoped Topology Classical

def survPred (u : ℕ → ℕ) (m : ℕ) : Prop := 0 < m ∧ ∀ i, ¬ u i ∣ m

noncomputable def survNth (u : ℕ → ℕ) : ℕ → ℕ := Nat.nth (survPred u)

def prefixProd (u : ℕ → ℕ) (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, u i

noncomputable def prodIndex (u : ℕ → ℕ) (x : ℕ) : ℕ := sSup {k : ℕ | prefixProd u k ≤ x}

noncomputable def partialDensity (u : ℕ → ℕ) (s : ℕ) : ℝ :=
  ∏ i ∈ Finset.range s, (1 - (1 : ℝ) / (u i : ℝ))

noncomputable def densityProd (u : ℕ → ℕ) : ℝ := ∏' i : ℕ, (1 - (1 : ℝ) / (u i : ℝ))

def GoodSeq (u : ℕ → ℕ) : Prop :=
  1 < u 0 ∧ StrictMono u ∧ (∀ i j, i ≠ j → Nat.Coprime (u i) (u j)) ∧
  Summable (fun i => (1 : ℝ) / u i) ∧
  ∀ ε > (0 : ℝ), ∀ᶠ x : ℕ in atTop, ∀ j : ℕ, survNth u j < x →
    (survNth u (j + 1) : ℝ) - survNth u j < (1 + ε) * prodIndex u x * (densityProd u)⁻¹

variable {u : ℕ → ℕ}

theorem two_le_u (h0 : 1 < u 0) (hmono : StrictMono u) (i : ℕ) : 2 ≤ u i :=
  h0.trans_le (hmono.monotone (Nat.zero_le i))

theorem add_two_le_u (h0 : 1 < u 0) (hmono : StrictMono u) (i : ℕ) : i + 2 ≤ u i := by
  induction i with
  | zero => exact h0
  | succ i ih => exact ih.trans_lt (hmono (Nat.lt_succ_self i))

private theorem prefix_succ (u : ℕ → ℕ) (k : ℕ) :
    prefixProd u (k + 1) = prefixProd u k * u k := Finset.prod_range_succ u k

theorem pow_two_le_prefixProd (h0 : 1 < u 0) (hmono : StrictMono u) (k : ℕ) :
    2 ^ k ≤ prefixProd u k := by
  induction k with
  | zero => simp [prefixProd]
  | succ k ih =>
    rw [pow_succ, prefix_succ]
    exact Nat.mul_le_mul ih (two_le_u h0 hmono k)

theorem prefixProd_pos (h0 : 1 < u 0) (hmono : StrictMono u) (k : ℕ) :
    0 < prefixProd u k := lt_of_lt_of_le (by positivity) (pow_two_le_prefixProd h0 hmono k)

theorem prefixProd_strictMono (h0 : 1 < u 0) (hmono : StrictMono u) :
    StrictMono (prefixProd u) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [prefix_succ]
  exact lt_mul_of_one_lt_right (prefixProd_pos h0 hmono k) (two_le_u h0 hmono k)

private theorem indices_bounded {f : ℕ → ℕ} (hf : StrictMono f) (x : ℕ) :
    BddAbove {k : ℕ | f k ≤ x} := ⟨x, fun k hk => (hf.id_le k).trans hk⟩

private theorem last_index {f : ℕ → ℕ} (hf : StrictMono f) {x : ℕ} (hx : f 0 ≤ x) :
    let k := sSup {j : ℕ | f j ≤ x}
    f k ≤ x ∧ x < f (k + 1) := by
  have hne : {j : ℕ | f j ≤ x}.Nonempty := ⟨0, hx⟩
  have hb := indices_bounded hf x
  refine ⟨hne.csSup_mem ((Set.finite_Iic x).subset fun j hj => (hf.id_le j).trans hj), ?_⟩
  exact lt_of_not_ge fun hle => (Nat.not_succ_le_self _) (le_csSup hb hle)

theorem bddAbove_prodIndex_set (h0 : 1 < u 0) (hmono : StrictMono u) (x : ℕ) :
    BddAbove {k : ℕ | prefixProd u k ≤ x} := indices_bounded (prefixProd_strictMono h0 hmono) x

theorem prodIndex_eq_iff (h0 : 1 < u 0) (hmono : StrictMono u) {x k : ℕ} (hx : 1 ≤ x) :
    prodIndex u x = k ↔ prefixProd u k ≤ x ∧ x < prefixProd u (k + 1) := by
  have hm := prefixProd_strictMono h0 hmono
  have hlast : prefixProd u (prodIndex u x) ≤ x ∧ x < prefixProd u (prodIndex u x + 1) :=
    last_index hm (by simpa [prefixProd] using hx)
  constructor
  · rintro rfl
    exact hlast
  · rintro ⟨hleft, hright⟩
    exact le_antisymm (Nat.le_of_lt_succ (hm.lt_iff_lt.mp (hlast.1.trans_lt hright)))
      (le_csSup (bddAbove_prodIndex_set h0 hmono x) hleft)

theorem prodIndex_prefixProd (h0 : 1 < u 0) (hmono : StrictMono u) (k : ℕ) :
    prodIndex u (prefixProd u k) = k :=
  (prodIndex_eq_iff h0 hmono (prefixProd_pos h0 hmono k)).mpr
    ⟨le_rfl, prefixProd_strictMono h0 hmono (Nat.lt_succ_self k)⟩

theorem prefixProd_le_of_prodIndex (h0 : 1 < u 0) (hmono : StrictMono u) {x : ℕ} (hx : 1 ≤ x) :
    prefixProd u (prodIndex u x) ≤ x := ((prodIndex_eq_iff h0 hmono hx).mp rfl).1

theorem lt_prefixProd_succ_prodIndex (h0 : 1 < u 0) (hmono : StrictMono u) {x : ℕ} (hx : 1 ≤ x) :
    x < prefixProd u (prodIndex u x + 1) := ((prodIndex_eq_iff h0 hmono hx).mp rfl).2

theorem prodIndex_mono (h0 : 1 < u 0) (hmono : StrictMono u) {x y : ℕ} (h1 : 1 ≤ x)
    (hxy : x ≤ y) : prodIndex u x ≤ prodIndex u y :=
  le_csSup (bddAbove_prodIndex_set h0 hmono y) ((prefixProd_le_of_prodIndex h0 hmono h1).trans hxy)

private theorem factor_pos (h0 : 1 < u 0) (hmono : StrictMono u) (i : ℕ) :
    0 < 1 - (1 : ℝ) / u i := by
  have hi : (1 : ℝ) < u i := by exact_mod_cast (show 1 < u i from two_le_u h0 hmono i)
  exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans hi)).mpr hi)

theorem partialDensity_pos (h0 : 1 < u 0) (hmono : StrictMono u) (s : ℕ) :
    0 < partialDensity u s := Finset.prod_pos (fun i _ => factor_pos h0 hmono i)

theorem partialDensity_antitone (h0 : 1 < u 0) (hmono : StrictMono u) :
    Antitone (partialDensity u) := by
  apply antitone_nat_of_succ_le
  intro s
  unfold partialDensity
  rw [Finset.prod_range_succ]
  exact mul_le_of_le_one_right (partialDensity_pos h0 hmono s).le (sub_le_self _ (by positivity))

theorem one_sub_sum_le_prod_sub {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ S, 0 ≤ f i) (hf1 : ∀ i ∈ S, f i ≤ 1) :
    1 - ∑ i ∈ S, f i ≤ ∏ i ∈ S, (1 - f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hsub := Finset.subset_insert i S
    have hsum := Finset.sum_nonneg (s := S) (f := f) (fun j hj => hf0 j (hsub hj))
    have hprod := ih (fun j hj => hf0 j (hsub hj)) (fun j hj => hf1 j (hsub hj))
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod
      (sub_nonneg.mpr (hf1 i (Finset.mem_insert_self _ _))))
    nlinarith [mul_nonneg (hf0 i (Finset.mem_insert_self _ _)) hsum]

private theorem summable_recip_norm (h0 : 1 < u 0) (hmono : StrictMono u)
    (hsum : Summable (fun i => (1 : ℝ) / u i)) :
    Summable (fun i => ‖(1 : ℝ) / u i‖) := by
  refine hsum.congr fun i => ?_
  have hu : (1 : ℝ) < u i := by exact_mod_cast (show 1 < u i from two_le_u h0 hmono i)
  exact (Real.norm_of_nonneg (div_nonneg zero_le_one (zero_lt_one.trans hu).le)).symm

theorem multipliable_density (h0 : 1 < u 0) (hmono : StrictMono u)
    (hsum : Summable (fun i => (1 : ℝ) / u i)) :
    Multipliable (fun i => (1 : ℝ) - 1 / (u i : ℝ)) :=
  multipliable_one_sub_of_summable (summable_recip_norm h0 hmono hsum)

theorem tendsto_partialDensity (h0 : 1 < u 0) (hmono : StrictMono u)
    (hsum : Summable (fun i => (1 : ℝ) / u i)) :
    Tendsto (partialDensity u) atTop (𝓝 (densityProd u)) :=
  (multipliable_density h0 hmono hsum).hasProd.tendsto_prod_nat

theorem densityProd_pos (h0 : 1 < u 0) (hmono : StrictMono u)
    (hsum : Summable (fun i => (1 : ℝ) / u i)) : 0 < densityProd u := by
  have hnonneg : 0 ≤ densityProd u := ge_of_tendsto (tendsto_partialDensity h0 hmono hsum)
    (Eventually.of_forall fun s => (partialDensity_pos h0 hmono s).le)
  have hne := tprod_one_add_ne_zero_of_summable (f := fun i => -((1 : ℝ) / u i))
    (fun i => by rw [← sub_eq_add_neg]; exact (factor_pos h0 hmono i).ne')
    (by simpa only [norm_neg] using summable_recip_norm h0 hmono hsum)
  apply lt_of_le_of_ne hnonneg
  simpa only [densityProd, ← sub_eq_add_neg] using hne.symm

theorem densityProd_le_partialDensity (h0 : 1 < u 0) (hmono : StrictMono u)
    (hsum : Summable (fun i => (1 : ℝ) / u i)) (s : ℕ) :
    densityProd u ≤ partialDensity u s :=
  le_of_tendsto (tendsto_partialDensity h0 hmono hsum)
    ((eventually_ge_atTop s).mono fun _ hs => partialDensity_antitone h0 hmono hs)

theorem densityProd_le_one (h0 : 1 < u 0) (hmono : StrictMono u)
    (hsum : Summable (fun i => (1 : ℝ) / u i)) : densityProd u ≤ 1 := by
  simpa only [partialDensity, Finset.range_zero, Finset.prod_empty] using
    densityProd_le_partialDensity h0 hmono hsum 0

private def representative (p m : ℕ) : ℕ := if m % p = 0 then p else m % p

private theorem representative_mem {p : ℕ} (hp : 0 < p) (m : ℕ) :
    representative p m ∈ Finset.Ioc 0 p := by
  rw [Finset.mem_Ioc, representative]
  split
  · exact ⟨hp, le_rfl⟩
  · exact ⟨Nat.pos_of_ne_zero (by assumption), (Nat.mod_lt m hp).le⟩

private theorem representative_mod (p m : ℕ) : representative p m ≡ m [MOD p] := by
  unfold representative Nat.ModEq
  split
  · rename_i hz
    rw [Nat.mod_self, hz]
  · exact Nat.mod_mod _ _

private theorem unique_in_period {a p m n : ℕ} (hm : m ∈ Finset.Ioc a (a + p))
    (hn : n ∈ Finset.Ioc a (a + p)) (he : m ≡ n [MOD p]) : m = n := by
  rw [Finset.mem_Ioc] at hm hn
  rcases lt_trichotomy m n with h | h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) he.dvd'
    omega
  · exact h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) he.symm.dvd'
    omega

private theorem crt_count (a p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hcop : p.Coprime q)
    (ok : ℕ → Prop) [DecidablePred ok]
    (hperiod : ∀ m n, m ≡ n [MOD p] → (ok m ↔ ok n)) :
    ((Finset.Ioc a (a + p * q)).filter fun m => ok m ∧ ¬ q ∣ m).card =
      ((Finset.Ioc 0 p).filter ok).card * (q - 1) := by
  let block := Finset.Ioc a (a + p * q)
  let pairs := Finset.Ioc 0 p ×ˢ Finset.range q
  let code := fun m : ℕ => (representative p m, m % q)
  have hmap : Set.MapsTo code block pairs := fun m _ => Finset.mem_product.mpr
    ⟨representative_mem hp m, Finset.mem_range.mpr (Nat.mod_lt m hq)⟩
  have hinj : Set.InjOn code block := by
    intro m hm n hn he
    apply unique_in_period hm hn
    apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    refine ⟨?_, congrArg Prod.snd he⟩
    have hfst : representative p m = representative p n := congrArg Prod.fst he
    have hrep := representative_mod p m
    rw [hfst] at hrep
    exact hrep.symm.trans (representative_mod p n)
  have hsurj : Set.SurjOn code block pairs :=
    Finset.surjOn_of_injOn_of_card_le code hmap hinj (by simp [pairs, block])
  let allowed := (Finset.Ioc 0 p).filter ok ×ˢ Finset.Ico 1 q
  have hgood (m : ℕ) : code m ∈ allowed ↔ ok m ∧ ¬ q ∣ m := by
    rw [show code m = (representative p m, m % q) from rfl]
    unfold allowed
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_Ico]
    change (representative p m ∈ Finset.Ioc 0 p ∧ ok (representative p m)) ∧
      (1 ≤ m % q ∧ m % q < q) ↔ _
    rw [and_iff_right (representative_mem hp m), hperiod _ _ (representative_mod p m),
      and_iff_left (Nat.mod_lt m hq), Nat.dvd_iff_mod_eq_zero, Nat.one_le_iff_ne_zero]
  calc
    _ = allowed.card := by
      apply Finset.card_nbij code
      · intro m hm
        exact (hgood m).mpr (Finset.mem_filter.mp hm).2
      · exact hinj.mono (fun _ hm => (Finset.mem_filter.mp hm).1)
      · intro pair hpair
        obtain ⟨hfst, hsnd⟩ := Finset.mem_product.mp hpair
        have hpair' : pair ∈ pairs := Finset.mem_product.mpr
          ⟨(Finset.mem_filter.mp hfst).1, Finset.mem_range.mpr (Finset.mem_Ico.mp hsnd).2⟩
        obtain ⟨m, hm, rfl⟩ := hsurj hpair'
        exact ⟨m, Finset.mem_filter.mpr ⟨hm, (hgood m).mp hpair⟩, rfl⟩
    _ = _ := by unfold allowed; rw [Finset.card_product, Nat.card_Ico]

theorem prefix_survivors_per_period (h0 : 1 < u 0) (hmono : StrictMono u)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (u i) (u j)) (s : ℕ) (a : ℕ) :
    (((Finset.Ioc a (a + prefixProd u s)).filter (fun m => ∀ i < s, ¬ u i ∣ m)).card : ℝ) =
      (prefixProd u s : ℝ) * partialDensity u s := by
  induction s generalizing a with
  | zero => simp [prefixProd, partialDensity]
  | succ s ih =>
    have hp := prefixProd_pos h0 hmono s
    have hq : 1 < u s := two_le_u h0 hmono s
    have hc : (prefixProd u s).Coprime (u s) :=
      Nat.coprime_prod_left_iff.mpr fun i hi => hcop i s (Finset.mem_range.mp hi).ne
    let ok := fun m => ∀ i < s, ¬ u i ∣ m
    have hperiod : ∀ m n, m ≡ n [MOD prefixProd u s] → (ok m ↔ ok n) := by
      intro m n he
      unfold ok
      refine forall_congr' fun i => forall_congr' fun hi => not_congr ?_
      have hd : u i ∣ prefixProd u s := Finset.dvd_prod_of_mem u (Finset.mem_range.mpr hi)
      exact he.dvd_iff hd
    have hfilter (block : Finset ℕ) :
        (block.filter fun m => ∀ i < s + 1, ¬ u i ∣ m) =
          (block.filter fun m => ok m ∧ ¬ u s ∣ m) := by
      exact Finset.filter_congr fun m _ => Nat.forall_lt_succ_right
    have hreal : (u s : ℝ) ≠ 0 := by exact_mod_cast (show 0 < u s from Nat.zero_lt_of_lt hq).ne'
    have hcount := crt_count a (prefixProd u s) (u s) hp (Nat.zero_lt_of_lt hq) hc ok hperiod
    rw [prefix_succ, hfilter, hcount, Nat.cast_mul, Nat.cast_sub hq.le, Nat.cast_one,
      Nat.cast_mul]
    have hprev : (((Finset.Ioc 0 (prefixProd u s)).filter ok).card : ℝ) =
        (prefixProd u s : ℝ) * partialDensity u s := by simpa only [zero_add] using ih 0
    rw [hprev]
    unfold partialDensity
    rw [Finset.prod_range_succ]
    field_simp

theorem interval_prefix_survivors_lower (h0 : 1 < u 0) (hmono : StrictMono u)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (u i) (u j)) (s a L : ℕ) :
    ((L : ℝ) - (prefixProd u s : ℝ)) * partialDensity u s ≤
      (((Finset.Ioc a (a + L)).filter (fun m => ∀ i < s, ¬ u i ∣ m)).card : ℝ) := by
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    by_cases hsmall : L ≤ prefixProd u s
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hsmall))
        (partialDensity_pos h0 hmono s).le).trans (Nat.cast_nonneg _)
    have hp := le_of_not_ge hsmall
    have hpos := prefixProd_pos h0 hmono s
    let rest := L - prefixProd u s
    have hshort := ih rest (Nat.sub_lt (hpos.trans_le hp) hpos)
    have hsplit : Finset.Ioc a (a + L) = Finset.Ioc a (a + rest) ∪
        Finset.Ioc (a + rest) (a + rest + prefixProd u s) := by
      rw [Finset.Ioc_union_Ioc_eq_Ioc (Nat.le_add_right _ _) (Nat.le_add_right _ _),
        Nat.add_assoc, show rest + prefixProd u s = L from Nat.sub_add_cancel hp]
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (Finset.Ioc_disjoint_Ioc_of_le le_rfl)), Nat.cast_add,
      prefix_survivors_per_period h0 hmono hcop]
    have hrest : (rest : ℝ) = (L : ℝ) - prefixProd u s := Nat.cast_sub hp
    rw [hrest] at hshort
    linarith

theorem infinite_survPred (h0 : 1 < u 0) (hmono : StrictMono u)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (u i) (u j))
    (hsum : Summable (fun i => (1 : ℝ) / u i)) : {m : ℕ | survPred u m}.Infinite := by
  intro hfin
  let weight := (Set.range u).indicator (fun m : ℕ => (1 : ℝ) / m)
  have hrange : Summable weight := by
    refine (hmono.injective.summable_iff (f := weight)
      (fun m hm => Set.indicator_of_notMem hm _)).mp ?_
    refine hsum.congr fun i => ?_
    exact (Set.indicator_of_mem (show u i ∈ Set.range u from ⟨i, rfl⟩)
      (fun m : ℕ => (1 : ℝ) / m)).symm
  have hpr : Summable (fun p : Nat.Primes => weight p.val) :=
    hrange.comp_injective Subtype.val_injective
  apply Nat.Primes.not_summable_one_div
  apply hpr.congr_cofinite
  change {p : Nat.Primes | ¬ weight p.val = (1 : ℝ) / p.val}.Finite
  refine (hfin.preimage (f := fun p : Nat.Primes => p.val) Subtype.val_injective.injOn).subset ?_
  intro p hp
  refine ⟨p.property.pos, ?_⟩
  intro i hd
  have he := (Nat.dvd_prime_two_le p.property (two_le_u h0 hmono i)).mp hd
  exact hp (Set.indicator_of_mem (show p.val ∈ Set.range u from ⟨i, he⟩) _)

theorem survPred_one (h0 : 1 < u 0) (hmono : StrictMono u) : survPred u 1 := by
  refine ⟨Nat.one_pos, fun i hd => ?_⟩
  exact (Nat.ne_of_gt (show 1 < u i from two_le_u h0 hmono i)) (Nat.eq_one_of_dvd_one hd)

theorem survNth_strictMono (h0 : 1 < u 0) (hmono : StrictMono u)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (u i) (u j))
    (hsum : Summable (fun i => (1 : ℝ) / u i)) : StrictMono (survNth u) :=
  Nat.nth_strictMono (infinite_survPred h0 hmono hcop hsum)

theorem survNth_mem (h0 : 1 < u 0) (hmono : StrictMono u)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (u i) (u j))
    (hsum : Summable (fun i => (1 : ℝ) / u i)) (j : ℕ) : survPred u (survNth u j) :=
  Nat.nth_mem_of_infinite (infinite_survPred h0 hmono hcop hsum) j

theorem survNth_zero (h0 : 1 < u 0) (hmono : StrictMono u)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (u i) (u j))
    (hsum : Summable (fun i => (1 : ℝ) / u i)) : survNth u 0 = 1 := by
  apply le_antisymm _ (survNth_mem h0 hmono hcop hsum 0).1
  obtain ⟨j, hj⟩ := Nat.subset_range_nth (p := survPred u) (show 1 ∈ Set.ofPred (survPred u) from
    survPred_one h0 hmono)
  exact ((survNth_strictMono h0 hmono hcop hsum).monotone (Nat.zero_le j)).trans_eq hj

theorem not_good_of_covered_intervals (h0 : 1 < u 0) (hmono : StrictMono u)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (u i) (u j))
    (hsum : Summable (fun i => (1 : ℝ) / u i))
    (hcovered : ∃ η > (0 : ℝ), ∀ N : ℕ, ∃ n ≥ N, ∃ y h : ℕ,
      1 ≤ y ∧ y < prefixProd u n ∧
      (1 + η) * (n : ℝ) * (densityProd u)⁻¹ ≤ (h : ℝ) ∧
      ∀ z ∈ Finset.Icc 1 h, ∃ i, u i ∣ (y + z)) : ¬ GoodSeq u := by
  intro hg
  obtain ⟨η, hη, hblocks⟩ := hcovered
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hg.2.2.2.2 η hη)
  obtain ⟨n, hn, y, h, hy, hyx, hsize, hcover⟩ := hblocks N
  let j := sSup {k : ℕ | survNth u k ≤ y}
  have hfirst : survNth u 0 ≤ y := (survNth_zero h0 hmono hcop hsum).trans_le hy
  have hlast : survNth u j ≤ y ∧ y < survNth u (j + 1) :=
    last_index (survNth_strictMono h0 hmono hcop hsum) hfirst
  have hnext : y + h < survNth u (j + 1) := by
    by_contra! hle
    have hz : survNth u (j + 1) - y ∈ Finset.Icc 1 h := by
      rw [Finset.mem_Icc]
      omega
    obtain ⟨i, hd⟩ := hcover _ hz
    rw [Nat.add_sub_of_le hlast.2.le] at hd
    exact (survNth_mem h0 hmono hcop hsum (j + 1)).2 i hd
  have hgap := hN (prefixProd u n) (hn.trans ((prefixProd_strictMono h0 hmono).id_le n))
    j (hlast.1.trans_lt hyx)
  rw [prodIndex_prefixProd h0 hmono] at hgap
  have hwide : (h : ℝ) < (survNth u (j + 1) : ℝ) - survNth u j := by
    apply lt_sub_iff_add_lt.mpr
    exact_mod_cast (show h + survNth u j < survNth u (j + 1) by omega)
  exact (lt_irrefl _) (hwide.trans_le (hgap.le.trans hsize))

theorem good_of_uncovered_windows (h0 : 1 < u 0) (hmono : StrictMono u)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (u i) (u j))
    (hsum : Summable (fun i => (1 : ℝ) / u i))
    (hwindows : ∀ ε > (0 : ℝ), ∃ T : ℕ, ∃ L_fn : ℕ → ℕ,
      (∀ t ≥ T, (L_fn t : ℝ) < (1 + ε) * (t : ℝ) * (densityProd u)⁻¹) ∧
      ∀ t ≥ T, ∀ y : ℕ, 1 ≤ y → y < prefixProd u (t + 1) →
        ∃ z ∈ Finset.Icc 1 (L_fn t), ∀ i, ¬ u i ∣ (y + z)) : GoodSeq u := by
  refine ⟨h0, hmono, hcop, hsum, ?_⟩
  intro ε hε
  obtain ⟨T, L_fn, hsize, hfree⟩ := hwindows ε hε
  filter_upwards [eventually_ge_atTop (prefixProd u T)] with x hx
  have ht : T ≤ prodIndex u x := by
    have hm := prodIndex_mono h0 hmono (prefixProd_pos h0 hmono T) hx
    rwa [prodIndex_prefixProd h0 hmono] at hm
  have hupper := lt_prefixProd_succ_prodIndex h0 hmono ((prefixProd_pos h0 hmono T).trans_le hx)
  intro j hj
  have hy := (survNth_mem h0 hmono hcop hsum j).1
  obtain ⟨z, hz, hsurv⟩ := hfree _ ht (survNth u j) hy (hj.trans hupper)
  obtain ⟨hz1, hzL⟩ := Finset.mem_Icc.mp hz
  have hnext : survNth u (j + 1) ≤ survNth u j + z := by
    apply le_of_not_gt
    intro hlt
    have hmem : survPred u (survNth u j + z) := ⟨by omega, hsurv⟩
    have hle : survNth u j + z ≤ survNth u j := Nat.le_nth_of_lt_nth_succ hlt hmem
    omega
  refine lt_of_le_of_lt ?_ (hsize _ ht)
  apply sub_le_iff_le_add.mpr
  exact_mod_cast (show survNth u (j + 1) ≤ L_fn (prodIndex u x) + survNth u j by omega)

end Conjectures.Erdos.P1101
