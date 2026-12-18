import Mathlib

namespace EEHB
open Polynomial Finset UniqueFactorizationMonoid

noncomputable section

abbrev P3 := Polynomial (ZMod 3)


def MoS : Submonoid P3 where
  carrier := {p | p.Monic}
  mul_mem' := fun ha hb => Polynomial.Monic.mul ha hb
  one_mem' := Polynomial.monic_one

abbrev Mo := ↥MoS
abbrev Alg := MonoidAlgebra ℤ Mo

lemma mo_monic (N : Mo) : (N : P3).Monic := N.2

lemma finT (d : ℕ) : {N : Mo | (N : P3).natDegree ≤ d}.Finite := by
  apply Set.Finite.of_finite_image (f := fun N : Mo => fun i : Fin (d+1) => (N : P3).coeff i)
    (Set.toFinite _)
  intro a ha b hb hab
  apply Subtype.ext
  ext i
  by_cases hi : i ≤ d
  · have := congrFun hab ⟨i, Nat.lt_succ_of_le hi⟩
    simpa using this
  · push Not at hi
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ha hi),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hb hi)]

def Tset (d : ℕ) : Finset Mo := (finT d).toFinset

lemma mem_Tset {d : ℕ} {N : Mo} : N ∈ Tset d ↔ (N : P3).natDegree ≤ d := by
  simp [Tset]

def tr (v : ℕ) (f : P3 → ℤ) : Alg := ∑ N ∈ Tset v, MonoidAlgebra.single N (f N)

lemma coeff_tr (v : ℕ) (f : P3 → ℤ) (N : Mo) :
    (tr v f).coeff N = if (N : P3).natDegree ≤ v then f N else 0 := by
  classical
  simp [tr, MonoidAlgebra.coeff_sum, Finsupp.single_apply, mem_Tset]

lemma deg_mul_mo (a b : Mo) :
    ((a * b : Mo) : P3).natDegree = (a : P3).natDegree + (b : P3).natDegree := by
  rw [Submonoid.coe_mul]
  exact (mo_monic a).natDegree_mul (mo_monic b)

open Classical in
def AD (N : Mo) : Finset (Mo × Mo) :=
  ((Tset (N : P3).natDegree) ×ˢ (Tset (N : P3).natDegree)).filter (fun p => p.1 * p.2 = N)

lemma mem_AD {N : Mo} {p : Mo × Mo} : p ∈ AD N ↔ p.1 * p.2 = N := by
  unfold AD
  simp only [Finset.mem_filter, Finset.mem_product, mem_Tset]
  constructor
  · exact fun h => h.2
  · intro h
    have := deg_mul_mo p.1 p.2
    rw [h] at this
    exact ⟨⟨by omega, by omega⟩, h⟩

lemma coeff_mul_AD (F G : Alg) (N : Mo) :
    (F * G).coeff N = ∑ p ∈ AD N, F.coeff p.1 * G.coeff p.2 :=
  MonoidAlgebra.coeff_mul_antidiag F G N (AD N) (fun {_} => mem_AD)

lemma coeff_one' (N : Mo) : (1 : Alg).coeff N = if N = 1 then 1 else 0 := by
  classical
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp [eq_comm]

lemma div_spec {N D : P3} (hD : D.Monic) (hN : N.Monic) (h : D ∣ N) :
    (N / D).Monic ∧ D * (N / D) = N := by
  obtain ⟨E, rfl⟩ := h
  have hD0 : D ≠ 0 := hD.ne_zero
  rw [mul_div_cancel_left₀ E hD0]
  exact ⟨hD.of_mul_monic_left hN, rfl⟩

lemma sum_AD_eq (dv : P3 → Finset P3)
    (hdv : ∀ N D : P3, N.Monic → (D ∈ dv N ↔ D.Monic ∧ D ∣ N))
    (N : Mo) (φ : P3 → P3 → ℤ) :
    ∑ p ∈ AD N, φ p.1 p.2 = ∑ D ∈ dv N, φ D ((N : P3) / D) := by
  have hN := mo_monic N
  refine Finset.sum_bij' (fun p _ => (p.1 : P3))
    (fun D hD => (⟨D, ((hdv _ _ hN).mp hD).1⟩,
      ⟨(N : P3) / D, (div_spec ((hdv _ _ hN).mp hD).1 hN ((hdv _ _ hN).mp hD).2).1⟩))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have h := mem_AD.mp hp
    refine (hdv _ _ hN).mpr ⟨mo_monic p.1, ?_⟩
    rw [← h, Submonoid.coe_mul]
    exact dvd_mul_right _ _
  · intro D hD
    apply mem_AD.mpr
    apply Subtype.ext
    rw [Submonoid.coe_mul]
    exact (div_spec ((hdv _ _ hN).mp hD).1 hN ((hdv _ _ hN).mp hD).2).2
  · intro p hp
    have h := mem_AD.mp hp
    have h' : (p.1 : P3) * (p.2 : P3) = N := by rw [← h, Submonoid.coe_mul]
    ext
    · rfl
    · simp only
      rw [← h', mul_div_cancel_left₀ _ (mo_monic p.1).ne_zero]
  · intro D hD
    rfl
  · intro p hp
    have h := mem_AD.mp hp
    have h' : (p.1 : P3) * (p.2 : P3) = N := by rw [← h, Submonoid.coe_mul]
    rw [← h', mul_div_cancel_left₀ _ (mo_monic p.1).ne_zero]

lemma coeff_mul_conv (dv : P3 → Finset P3)
    (hdv : ∀ N D : P3, N.Monic → (D ∈ dv N ↔ D.Monic ∧ D ∣ N)) (v : ℕ)
    (F G : Alg) (f g : P3 → ℤ)
    (hF : ∀ N : Mo, (N : P3).natDegree ≤ v → F.coeff N = f N)
    (hG : ∀ N : Mo, (N : P3).natDegree ≤ v → G.coeff N = g N)
    (N : Mo) (hN : (N : P3).natDegree ≤ v) :
    (F * G).coeff N = ∑ D ∈ dv N, f D * g ((N : P3) / D) := by
  rw [coeff_mul_AD, ← sum_AD_eq dv hdv N (fun D E => f D * g E)]
  apply Finset.sum_congr rfl
  intro p hp
  have h := deg_mul_mo p.1 p.2
  rw [mem_AD.mp hp] at h
  rw [hF p.1 (by omega), hG p.2 (by omega)]

def J (v : ℕ) : Ideal Alg :=
  { carrier := {F | ∀ N : Mo, (N : P3).natDegree ≤ v → F.coeff N = 0}, add_mem' := by
      intro a b ha hb N hN
      simp [MonoidAlgebra.coeff_add, ha N hN, hb N hN]
    zero_mem' := by
      intro N hN
      simp
    smul_mem' := by
      intro c F hF N hN
      show (c * F).coeff N = 0
      rw [coeff_mul_AD]
      apply Finset.sum_eq_zero
      intro p hp
      have h := deg_mul_mo p.1 p.2
      rw [mem_AD.mp hp] at h
      rw [hF p.2 (by omega), mul_zero] }

def Van (v m : ℕ) (F : Alg) : Prop :=
  ∀ N : Mo, (N : P3).natDegree < m → (N : P3).natDegree ≤ v → F.coeff N = 0

lemma van_mul {v a b : ℕ} {F G : Alg} (hF : Van v a F) (hG : Van v b G) :
    Van v (a + b) (F * G) := by
  intro N hN hNv
  rw [coeff_mul_AD]
  apply Finset.sum_eq_zero
  intro p hp
  have h := deg_mul_mo p.1 p.2
  rw [mem_AD.mp hp] at h
  by_cases h1 : ((p.1 : Mo) : P3).natDegree < a
  · rw [hF p.1 h1 (by omega), zero_mul]
  · rw [hG p.2 (by omega) (by omega), mul_zero]

lemma van_pow {v m : ℕ} {F : Alg} (hF : Van v m F) (k : ℕ) : Van v (k * m) (F ^ k) := by
  induction k with
  | zero => intro N hN; simp at hN
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact van_mul ih hF

lemma coeff_pow_conv (dv : P3 → Finset P3)
    (hdv : ∀ N D : P3, N.Monic → (D ∈ dv N ↔ D.Monic ∧ D ∣ N)) (v : ℕ) (f : P3 → ℤ)
    (cp : ℕ → P3 → ℤ) (hcp0 : ∀ N, cp 0 N = if N = 1 then 1 else 0)
    (hcpS : ∀ e N, cp (e + 1) N = ∑ D ∈ dv N, cp e D * f (N / D)) (e : ℕ) :
    ∀ N : Mo, (N : P3).natDegree ≤ v → ((tr v f) ^ e).coeff N = cp e N := by
  induction e with
  | zero =>
    intro N _
    rw [pow_zero, coeff_one', hcp0]
    by_cases h : N = 1
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'
      exact h (Subtype.ext (by simpa using h'))
  | succ e ih =>
    intro N hN
    rw [pow_succ, hcpS]
    exact coeff_mul_conv dv hdv v _ _ _ f ih (fun N hN => by rw [coeff_tr, if_pos hN]) N hN

lemma binom {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    1 - (1 - a) ^ k = ∑ j ∈ Finset.Icc 1 k, ((-1 : ℤ) ^ (j - 1) * (k.choose j : ℤ)) • a ^ j := by
  have e1 : (1 - a) ^ k = ∑ j ∈ range (k + 1), (-a) ^ j * 1 ^ (k - j) * (k.choose j : R) := by
    rw [← add_pow]; ring
  have e2 : Finset.Icc 1 k = (range k).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro h; exact ⟨j - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [e1, Finset.sum_range_succ', e2, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, pow_zero, one_pow, mul_one, Nat.choose_zero_right,
    Nat.cast_one, Nat.add_sub_cancel, zsmul_eq_mul]
  rw [sub_add_cancel_right, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  rw [neg_pow]
  ring

lemma nf_monic {N p : P3} (hp : p ∈ normalizedFactors N) : p.Monic := by
  have h1 := normalize_normalized_factor p hp
  have h0 : p ≠ 0 := (prime_of_normalized_factor p hp).ne_zero
  rw [← h1]
  exact monic_normalize h0

lemma prod_nf_monic {D : P3} (hD : D.Monic) : (normalizedFactors D).prod = D := by
  rw [prod_normalizedFactors_eq hD.ne_zero, hD.normalize_eq_self]

lemma nf_prod_sub {N : P3} {m : Multiset P3} (hm : m ≤ normalizedFactors N) :
    normalizedFactors m.prod = m := by
  rw [normalizedFactors_prod_eq m (fun a ha =>
    (prime_of_normalized_factor a (Multiset.mem_of_le hm ha)).irreducible)]
  conv_rhs => rw [← Multiset.map_id m]
  apply Multiset.map_congr rfl
  intro a ha
  exact normalize_normalized_factor a (Multiset.mem_of_le hm ha)

lemma prod_sub_monic {N : P3} {m : Multiset P3} (hm : m ≤ normalizedFactors N) :
    m.prod.Monic := by
  have := monic_multiset_prod_of_monic m id (fun i hi => nf_monic (Multiset.mem_of_le hm hi))
  simpa using this

lemma divsum (dv : P3 → Finset P3)
    (hdv : ∀ N D : P3, N.Monic → (D ∈ dv N ↔ D.Monic ∧ D ∣ N))
    (N : P3) (hN : N.Monic) (h : P3 → ℤ) :
    ∑ D ∈ dv N, h D = ∑ m ∈ (normalizedFactors N).powerset.toFinset, h m.prod := by
  apply Finset.sum_nbij' (fun D => normalizedFactors D) (fun m => m.prod)
  · intro D hD
    have hD' := (hdv _ _ hN).mp hD
    simp only [Multiset.mem_toFinset, Multiset.mem_powerset]
    exact (dvd_iff_normalizedFactors_le_normalizedFactors hD'.1.ne_zero hN.ne_zero).mp hD'.2
  · intro m hm
    simp only [Multiset.mem_toFinset, Multiset.mem_powerset] at hm
    refine (hdv _ _ hN).mpr ⟨prod_sub_monic hm, ?_⟩
    have := Multiset.prod_dvd_prod_of_le hm
    rwa [prod_nf_monic hN] at this
  · intro D hD
    exact prod_nf_monic ((hdv _ _ hN).mp hD).1
  · intro m hm
    simp only [Multiset.mem_toFinset, Multiset.mem_powerset] at hm
    exact nf_prod_sub hm
  · intro D hD
    rw [prod_nf_monic ((hdv _ _ hN).mp hD).1]

lemma msum (F : Multiset P3) :
    ∑ m ∈ F.powerset.toFinset, (if m.Nodup then (-1 : ℤ) ^ (Multiset.card m) else 0) =
      if F = 0 then 1 else 0 := by
  rw [← Finset.sum_filter]
  have : ∑ m ∈ F.powerset.toFinset with m.Nodup, (-1 : ℤ) ^ (Multiset.card m) =
      ∑ s ∈ F.toFinset.powerset, (-1 : ℤ) ^ s.card := by
    apply Finset.sum_nbij' (fun m => m.toFinset) (fun s => s.val)
    · intro m hm
      simp only [Finset.mem_filter, Multiset.mem_toFinset,
        Multiset.mem_powerset] at hm
      simp only [Finset.mem_powerset]
      intro x hx
      simp only [Multiset.mem_toFinset] at hx ⊢
      exact Multiset.mem_of_le hm.1 hx
    · intro s hs
      simp only [Finset.mem_powerset] at hs
      simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset]
      refine ⟨?_, s.nodup⟩
      rw [Multiset.le_iff_subset s.nodup]
      intro x hx
      have := hs hx
      simpa using this
    · intro m hm
      simp only [Finset.mem_filter] at hm
      simp [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hm.2]
    · intro s hs
      simp
    · intro m hm
      simp only [Finset.mem_filter] at hm
      rw [Multiset.toFinset_card_of_nodup hm.2]
  rw [this, Finset.sum_powerset_neg_one_pow_card]
  simp [Multiset.toFinset_eq_empty]

open Classical in
lemma mob (dv : P3 → Finset P3)
    (hdv : ∀ N D : P3, N.Monic → (D ∈ dv N ↔ D.Monic ∧ D ∣ N)) (N : P3) (hN : N.Monic) :
    ∑ D ∈ dv N, (if Squarefree D then (-1 : ℤ) ^ (Multiset.card (normalizedFactors D)) else 0) =
      if N = 1 then 1 else 0 := by
  rw [divsum dv hdv N hN]
  rw [Finset.sum_congr rfl (g := fun m => if m.Nodup then (-1 : ℤ) ^ (Multiset.card m) else 0)]
  · rw [msum]
    have hiff : normalizedFactors N = 0 ↔ N = 1 := by
      rw [normalizedFactors_eq_zero_iff hN.ne_zero, hN.isUnit_iff]
    simp only [hiff]
  · intro m hm
    simp only [Multiset.mem_toFinset, Multiset.mem_powerset] at hm
    have hm0 : m.prod ≠ 0 := (prod_sub_monic hm).ne_zero
    simp only [squarefree_iff_nodup_normalizedFactors hm0, nf_prod_sub hm]

lemma cnt_filter (F : Multiset P3) (p : P3) :
    (F.powerset.toFinset.filter (fun m => m.toFinset = {p})).card = F.count p := by
  have : F.powerset.toFinset.filter (fun m => m.toFinset = {p}) =
      (Finset.Icc 1 (F.count p)).image (fun j => Multiset.replicate j p) := by
    ext m
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset, Finset.mem_image,
      Finset.mem_Icc]
    constructor
    · rintro ⟨hle, hfs⟩
      have hall : ∀ b ∈ m, b = p := by
        intro b hb
        have : b ∈ m.toFinset := Multiset.mem_toFinset.mpr hb
        rw [hfs] at this
        simpa using this
      have hm := Multiset.eq_replicate_card.mpr hall
      refine ⟨Multiset.card m, ⟨?_, ?_⟩, hm.symm⟩
      · rcases Nat.eq_zero_or_pos (Multiset.card m) with h | h
        · exfalso
          rw [Multiset.card_eq_zero] at h
          subst h
          simp at hfs
        · exact h
      · rw [hm] at hle
        exact Multiset.le_count_iff_replicate_le.mpr hle
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
      refine ⟨Multiset.le_count_iff_replicate_le.mp hj2, ?_⟩
      rw [Multiset.toFinset_replicate, if_neg (by omega)]
  rw [this, Finset.card_image_of_injective _ (Multiset.replicate_left_injective p)]
  simp

lemma lamsum (dv : P3 → Finset P3)
    (hdv : ∀ N D : P3, N.Monic → (D ∈ dv N ↔ D.Monic ∧ D ∣ N)) (N : P3) (hN : N.Monic) :
    ∑ D ∈ dv N, (if (normalizedFactors D).toFinset.card = 1 then
        ((∑ p ∈ (normalizedFactors D).toFinset, p.natDegree : ℕ) : ℤ) else 0) =
      (N.natDegree : ℤ) := by
  rw [divsum dv hdv N hN]
  have step1 : ∀ m ∈ (normalizedFactors N).powerset.toFinset,
      (if (normalizedFactors m.prod).toFinset.card = 1 then
        ((∑ p ∈ (normalizedFactors m.prod).toFinset, p.natDegree : ℕ) : ℤ) else 0) =
      ∑ p ∈ (normalizedFactors N).toFinset,
        if m.toFinset = {p} then (p.natDegree : ℤ) else 0 := by
    intro m hm
    simp only [Multiset.mem_toFinset, Multiset.mem_powerset] at hm
    rw [nf_prod_sub hm]
    split_ifs with h1
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have haF : a ∈ (normalizedFactors N).toFinset := by
        have : a ∈ m.toFinset := by rw [ha]; exact Finset.mem_singleton_self a
        simp only [Multiset.mem_toFinset] at this ⊢
        exact Multiset.mem_of_le hm this
      rw [ha]
      simp only [Finset.sum_singleton, Finset.singleton_inj, Finset.sum_ite_eq, if_pos haF]
    · symm
      apply Finset.sum_eq_zero
      intro p _
      rw [if_neg]
      intro h
      rw [h] at h1
      simp at h1
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  have step3 : ∀ p ∈ (normalizedFactors N).toFinset,
      ∑ m ∈ (normalizedFactors N).powerset.toFinset,
        (if m.toFinset = {p} then (p.natDegree : ℤ) else 0) =
      ((normalizedFactors N).count p : ℤ) * p.natDegree := by
    intro p _
    rw [← Finset.sum_filter, Finset.sum_const, cnt_filter, nsmul_eq_mul]
  rw [Finset.sum_congr rfl step3]
  have hdeg : N.natDegree = ∑ p ∈ (normalizedFactors N).toFinset,
      (normalizedFactors N).count p * p.natDegree := by
    conv_lhs => rw [← prod_nf_monic hN]
    rw [natDegree_multiset_prod_of_monic _ (fun f hf => nf_monic hf),
      Finset.sum_multiset_map_count]
    simp [smul_eq_mul]
  rw [hdeg]
  push_cast
  rfl

lemma negpow (n : ℕ) : ((-1 : ℤ) ^ n) = if n % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, if_pos (Nat.even_iff.mp h)]
  · rw [h.neg_one_pow, if_neg (by rw [Nat.odd_iff] at h; omega)]

def LamF (D : P3) : ℤ :=
  if (normalizedFactors D).toFinset.card = 1 then
    ((∑ p ∈ (normalizedFactors D).toFinset, p.natDegree : ℕ) : ℤ) else 0

lemma lamsum' (dv : P3 → Finset P3)
    (hdv : ∀ N D : P3, N.Monic → (D ∈ dv N ↔ D.Monic ∧ D ∣ N)) (N : P3) (hN : N.Monic) :
    ∑ D ∈ dv N, LamF D = (N.natDegree : ℤ) := lamsum dv hdv N hN

lemma mem_J {v : ℕ} {F : Alg} : F ∈ J v ↔ ∀ N : Mo, (N : P3).natDegree ≤ v → F.coeff N = 0 :=
  Iff.rfl

lemma five_pairs (x : Fin 5 → ℝ) (hpos : ∀ i, 0 < x i) (hmono : Monotone x)
    (hsum : (∑ i : Fin 5, x i) = 1) :
    (@Finset.filter (Fin 5 × Fin 5) (fun p => p.1 < p.2 ∧ x p.1 + x p.2 ≤ (1 : ℝ) / 3)
      (Classical.decPred _) Finset.univ).card ≤ 6 := by
  rw [Fin.sum_univ_five] at hsum
  have h01 : x 0 ≤ x 1 := hmono (by decide)
  have h12 : x 1 ≤ x 2 := hmono (by decide)
  have h23 : x 2 ≤ x 3 := hmono (by decide)
  have h34 : x 3 ≤ x 4 := hmono (by decide)
  have hp0 := hpos 0
  by_cases hA : x 0 + x 4 ≤ 1 / 3
  · have hB : 1 / 3 < x 1 + x 3 := by
      by_contra hc
      push Not at hc
      linarith
    calc _ ≤ (Finset.univ.filter
          (fun p : Fin 5 × Fin 5 => p.1 < p.2 ∧ ¬ (1 ≤ p.1 ∧ 3 ≤ p.2))).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          refine ⟨hp.1, ?_⟩
          rintro ⟨h1, h3⟩
          have e1 : x 1 ≤ x p.1 := hmono h1
          have e3 : x 3 ≤ x p.2 := hmono h3
          linarith [hp.2]
      _ ≤ 6 := by decide
  · push Not at hA
    calc _ ≤ (Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2 ∧ p.2 ≠ 4)).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          refine ⟨hp.1, ?_⟩
          intro h4
          have e0 : x 0 ≤ x p.1 := hmono (Fin.zero_le _)
          rw [h4] at hp
          linarith [hp.2]
      _ ≤ 6 := by decide

end
end EEHB

theorem Conjectures.TwinPrimes.F3bgcFivePrimePairsAndHeathBrown : (
by
  classical
  exact (
  let poly3 : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monic3 : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => Polynomial.X ^ k + poly3 k c;
  let monicSet3 : ℕ → Finset (Polynomial (ZMod 3)) := fun d =>
    @Finset.image (Fin d → ZMod 3) (Polynomial (ZMod 3)) (Classical.decEq _) (monic3 d) Finset.univ;
  let vecSet3 : ℕ → Finset (Polynomial (ZMod 3)) := fun d =>
    @Finset.image (Fin d → ZMod 3) (Polynomial (ZMod 3)) (Classical.decEq _) (poly3 d) Finset.univ;
  let primeSet3 : ℕ → Finset (Polynomial (ZMod 3)) := fun d =>
    @Finset.filter (Polynomial (ZMod 3)) (fun P => Irreducible P) (Classical.decPred _) (monicSet3 d);
  let mu3 : Polynomial (ZMod 3) → ℝ := fun F =>
    if ¬F.Monic then 0 else if ¬Squarefree F then 0
    else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  let lam3 : Polynomial (ZMod 3) → ℝ := fun F =>
    if ¬F.Monic then 0 else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  let vonM3 : Polynomial (ZMod 3) → ℝ := fun F =>
    if ¬F.Monic ∨ F.natDegree = 0 then 0 else
      let fac := (UniqueFactorizationMonoid.normalizedFactors F).toFinset;
      if fac.card = 1 then ((∑ p ∈ fac, p.natDegree : ℕ) : ℝ) else 0;
  (∀ x : Fin 5 → ℝ,
    (∀ i, 0 < x i) → Monotone x → (∑ i : Fin 5, x i) = 1 →
    (@Finset.filter (Fin 5 × Fin 5) (fun p => p.1 < p.2 ∧ x p.1 + x p.2 ≤ (1 : ℝ) / 3) (Classical.decPred _) Finset.univ).card ≤ 6) ∧
  (∀ (v k Z : ℕ) (q : Polynomial (ZMod 3)),
    1 ≤ v → 1 ≤ k → v < k * (Z + 1) → q.Monic → q.natDegree = v →
    let muZ : Polynomial (ZMod 3) → ℤ := fun D =>
      if D.Monic ∧ Squarefree D ∧ D.natDegree ≤ Z then
        if (UniqueFactorizationMonoid.normalizedFactors D).card % 2 = 0 then 1 else -1
      else 0;
    let oneP : Polynomial (ZMod 3) → ℤ := fun D => if D.Monic then 1 else 0;
    let degL : Polynomial (ZMod 3) → ℤ := fun D => if D.Monic then (D.natDegree : ℤ) else 0;
    let divs : Polynomial (ZMod 3) → Finset (Polynomial (ZMod 3)) := fun N =>
      @Finset.filter (Polynomial (ZMod 3)) (fun D => D ∣ N) (Classical.decPred _) ((Finset.range (N.natDegree + 1)).biUnion monicSet3);
    let conv : (Polynomial (ZMod 3) → ℤ) → (Polynomial (ZMod 3) → ℤ) → Polynomial (ZMod 3) → ℤ :=
      fun f g N => ∑ D ∈ divs N, f D * g (N / D);
    let convPow : (Polynomial (ZMod 3) → ℤ) → ℕ → Polynomial (ZMod 3) → ℤ :=
      fun f e => Nat.rec (fun N => if N = 1 then 1 else 0) (fun _ acc => conv acc f) e;
    ((if (UniqueFactorizationMonoid.normalizedFactors q).toFinset.card = 1 then
        ((∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors q).toFinset, p.natDegree : ℕ) : ℤ) else 0) =
      ∑ j ∈ Finset.Icc 1 k, ((-1 : ℤ) ^ (j - 1)) * (Nat.choose k j : ℤ) *
        conv (conv (convPow muZ j) (convPow oneP (j - 1))) degL q))
)) := by
  intro poly3 monic3 monicSet3 vecSet3 primeSet3 mu3 lam3 vonM3
  refine ⟨?_, ?_⟩
  · intro x hpos hmono hsum
    exact EEHB.five_pairs x hpos hmono hsum
  · intro v k Z q hv hk hvk hq hqd muZ oneP degL divs conv convPow
    classical
    have hms : ∀ d p, p ∈ monicSet3 d ↔ p.Monic ∧ p.natDegree = d := by
      intro d p
      simp only [monicSet3, monic3, poly3, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, rfl⟩
        have hdeg := Polynomial.degree_sum_fin_lt c
        refine ⟨Polynomial.monic_X_pow_add hdeg, ?_⟩
        rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
          Polynomial.natDegree_X_pow]
      · rintro ⟨hm, rfl⟩
        refine ⟨fun i => p.coeff i, ?_⟩
        conv_rhs => rw [hm.as_sum]
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (p.coeff i) * Polynomial.X ^ i) _
    have hdivs : ∀ N D : EEHB.P3, N.Monic → (D ∈ divs N ↔ D.Monic ∧ D ∣ N) := by
      intro N D hN
      simp only [divs, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, hms]
      constructor
      · rintro ⟨⟨d, -, hD, -⟩, hdvd⟩
        exact ⟨hD, hdvd⟩
      · rintro ⟨hD, hdvd⟩
        refine ⟨⟨D.natDegree, ?_, hD, rfl⟩, hdvd⟩
        have := Polynomial.natDegree_le_of_dvd hdvd hN.ne_zero
        omega
    have hqv : q.natDegree ≤ v := hqd.le
    let q' : EEHB.Mo := ⟨q, hq⟩
    have hspec : ∀ f : Polynomial (ZMod 3) → ℤ, ∀ N : EEHB.Mo,
        (N : Polynomial (ZMod 3)).natDegree ≤ v → (EEHB.tr v f).coeff N = f N :=
      fun f N hN => by rw [EEHB.coeff_tr, if_pos hN]
    have hvan1 : EEHB.Van v (Z + 1) (1 - EEHB.tr v muZ * EEHB.tr v oneP) := by
      intro N hNZ hNv
      have hNm := EEHB.mo_monic N
      rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        EEHB.coeff_mul_conv divs hdivs v _ _ muZ oneP (hspec muZ) (hspec oneP) N hNv,
        EEHB.coeff_one']
      rw [Finset.sum_congr rfl (g := fun D => if Squarefree D then
          (-1 : ℤ) ^ (Multiset.card (UniqueFactorizationMonoid.normalizedFactors D)) else 0)]
      · rw [EEHB.mob divs hdivs _ hNm]
        by_cases h : N = 1
        · subst h
          simp
        · have h2 : ¬ ((N : Polynomial (ZMod 3)) = 1) :=
            fun h' => h (Subtype.ext (by simpa using h'))
          rw [if_neg h, if_neg h2]
          simp
      · intro D hD
        obtain ⟨hDm, hDd⟩ := (hdivs _ _ hNm).mp hD
        have hdeg : D.natDegree ≤ Z := by
          have := Polynomial.natDegree_le_of_dvd hDd hNm.ne_zero
          omega
        have hq2 := (EEHB.div_spec hDm hNm hDd).1
        simp only [muZ, oneP, if_pos hq2, mul_one]
        by_cases hsq : Squarefree D
        · rw [if_pos ⟨hDm, hsq, hdeg⟩, if_pos hsq, EEHB.negpow]
        · rw [if_neg (fun h => hsq h.2.1), if_neg hsq]
    have hJ1 : (1 - EEHB.tr v muZ * EEHB.tr v oneP) ^ k ∈ EEHB.J v :=
      EEHB.mem_J.mpr (fun N hN => EEHB.van_pow hvan1 k N (lt_of_le_of_lt hN hvk) hN)
    have hJ2 : EEHB.tr v EEHB.LamF * EEHB.tr v oneP - EEHB.tr v degL ∈ EEHB.J v := by
      refine EEHB.mem_J.mpr (fun N hN => ?_)
      have hNm := EEHB.mo_monic N
      rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        EEHB.coeff_mul_conv divs hdivs v _ _ EEHB.LamF oneP (hspec _) (hspec oneP) N hN,
        hspec degL N hN]
      rw [Finset.sum_congr rfl (g := EEHB.LamF)]
      · rw [EEHB.lamsum' divs hdivs _ hNm]
        simp only [degL, if_pos hNm, sub_self]
      · intro D hD
        obtain ⟨hDm, hDd⟩ := (hdivs _ _ hNm).mp hD
        simp only [oneP, if_pos (EEHB.div_spec hDm hNm hDd).1, mul_one]
    let π := Ideal.Quotient.mk (EEHB.J v)
    have e1 : π ((1 - EEHB.tr v muZ * EEHB.tr v oneP) ^ k) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hJ1
    have e2 : π (EEHB.tr v EEHB.LamF * EEHB.tr v oneP) = π (EEHB.tr v degL) :=
      Ideal.Quotient.eq.mpr hJ2
    have key : π (EEHB.tr v EEHB.LamF) = π (∑ j ∈ Finset.Icc 1 k,
        ((-1 : ℤ) ^ (j - 1) * (k.choose j : ℤ)) •
          ((EEHB.tr v muZ ^ j * EEHB.tr v oneP ^ (j - 1)) * EEHB.tr v degL)) := by
      have h1 : π (EEHB.tr v EEHB.LamF) = π (EEHB.tr v EEHB.LamF) *
          (1 - π ((1 - EEHB.tr v muZ * EEHB.tr v oneP) ^ k)) := by
        rw [e1]; ring
      rw [h1, map_pow, map_sub, map_one, map_mul, EEHB.binom, Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [map_zsmul, mul_smul_comm]
      congr 1
      rw [Nat.add_sub_cancel, map_mul, map_mul, map_pow, map_pow, ← e2, map_mul]
      ring
    have hdiff := Ideal.Quotient.eq.mp key
    have hc := (EEHB.mem_J.mp hdiff) q' hqv
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero, hspec _ q' hqv] at hc
    show EEHB.LamF q = _
    rw [hc, MonoidAlgebra.coeff_sum, Finset.sum_apply']
    apply Finset.sum_congr rfl
    intro j _
    rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    congr 1
    have hpowM := EEHB.coeff_pow_conv divs hdivs v muZ (fun e => convPow muZ e)
      (fun N => rfl) (fun e N => rfl) j
    have hpowZ := EEHB.coeff_pow_conv divs hdivs v oneP (fun e => convPow oneP e)
      (fun N => rfl) (fun e N => rfl) (j - 1)
    have hinner : ∀ N : EEHB.Mo, (N : Polynomial (ZMod 3)).natDegree ≤ v →
        (EEHB.tr v muZ ^ j * EEHB.tr v oneP ^ (j - 1)).coeff N =
          conv (convPow muZ j) (convPow oneP (j - 1)) N :=
      fun N hN => EEHB.coeff_mul_conv divs hdivs v _ _ _ _ hpowM hpowZ N hN
    exact EEHB.coeff_mul_conv divs hdivs v _ _ _ degL hinner (hspec degL) q' hqv
