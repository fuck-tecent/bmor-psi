import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

namespace Conjectures.Goldbach.R32SidonSingerAux

private lemma mul_cube_sub_one (q : ℕ) (hq : 1 ≤ q) :
    (q - 1) * (q ^ 2 + q + 1) = q ^ 3 - 1 := by
  have hq3 : 1 ≤ q ^ 3 := one_le_pow₀ hq
  zify [hq, hq3]
  ring

private lemma singer_exists (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    ∃ A : Finset (ZMod ((p ^ k) ^ 2 + p ^ k + 1)), A.card = p ^ k + 1 ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
        Multiset.ofList [a, b] = Multiset.ofList [c, d] := by
  classical
  have hfact : Fact p.Prime := ⟨hp⟩
  set q : ℕ := p ^ k
  set n : ℕ := q ^ 2 + q + 1
  have hp2 : 2 ≤ p := hp.two_le
  have hk_ne : k ≠ 0 := by omega
  have hq2 : 2 ≤ q := le_trans hp2 (Nat.le_self_pow hk_ne p)
  have hq1 : 1 ≤ q := by omega
  have hq_pos : 0 < q := by omega
  have hn_gt1 : 1 < n := by
    have : 4 ≤ q ^ 2 := by nlinarith
    omega
  have hn_ne : NeZero n := ⟨by omega⟩
  have hq3_sub : (q - 1) * n = q ^ 3 - 1 := mul_cube_sub_one q hq1
  let K := GaloisField p (3 * k)
  let : Fintype K := Fintype.ofFinite K
  have h3k_ne : 3 * k ≠ 0 := by omega
  have hK_card : Fintype.card K = q ^ 3 := by
    have h1 := GaloisField.card p (3 * k) h3k_ne
    rw [Nat.card_eq_fintype_card] at h1
    rw [h1, show p ^ (3 * k) = q ^ 3 by rw [mul_comm, pow_mul]]
  have hKu_card : Fintype.card Kˣ = q ^ 3 - 1 := by
    rw [Fintype.card_units, hK_card]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hg_ord : orderOf g = q ^ 3 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hKu_card]
  have hpow_surj : ∀ x : K, x ≠ 0 → ∃ m : ℕ, (g : K) ^ m = x := by
    intro x hx
    let u : Kˣ := Units.mk0 x hx
    have hu : u ∈ Subgroup.zpowers g := hg u
    rcases Subgroup.mem_zpowers_iff.mp hu with ⟨z, hz⟩
    have hord_pos : 0 < orderOf g := orderOf_pos g
    have hnn : 0 ≤ z % (orderOf g : ℤ) := Int.emod_nonneg z (by omega)
    have hgu : g ^ (z % (orderOf g : ℤ)).toNat = u := by
      rw [← hz, ← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_mod_orderOf]
    exact ⟨(z % (orderOf g : ℤ)).toNat, by simpa [u] using congrArg (fun t : Kˣ => (t : K)) hgu⟩
  have hg_ne : (g : K) ≠ 0 := g.ne_zero
  -- Subfield F = {x : K | x ^ q = x}
  let F : Finset K := Finset.univ.filter (fun x : K => x ^ q = x)
  have mem_F : ∀ x : K, x ∈ F ↔ x ^ q = x := by
    intro x; simp [F]
  have zero_mem_F : (0 : K) ∈ F := by
    rw [mem_F, zero_pow (by omega)]
  have one_mem_F : (1 : K) ∈ F := by
    rw [mem_F, one_pow]
  have add_mem_F : ∀ {x y : K}, x ∈ F → y ∈ F → x + y ∈ F := by
    intro x y hx hy
    rw [mem_F] at hx hy ⊢
    rw [show q = p ^ k from rfl, add_pow_char_pow, hx, hy]
  have neg_mem_F : ∀ {x : K}, x ∈ F → -x ∈ F := by
    intro x hx
    rw [mem_F] at hx ⊢
    rw [neg_pow, show q = p ^ k from rfl, neg_one_pow_char_pow, hx, neg_one_mul]
  have sub_mem_F : ∀ {x y : K}, x ∈ F → y ∈ F → x - y ∈ F := by
    intro x y hx hy
    rw [sub_eq_add_neg]
    exact add_mem_F hx (neg_mem_F hy)
  have mul_mem_F : ∀ {x y : K}, x ∈ F → y ∈ F → x * y ∈ F := by
    intro x y hx hy
    rw [mem_F] at hx hy ⊢
    rw [mul_pow, hx, hy]
  have inv_mem_F : ∀ {x : K}, x ∈ F → x⁻¹ ∈ F := by
    intro x hx
    rw [mem_F] at hx ⊢
    rw [inv_pow, hx]
  have pow_mem_F_iff : ∀ m : ℕ, (g : K) ^ m ∈ F ↔ n ∣ m := by
    intro m
    rw [mem_F]
    have hpow_ne : (g : K) ^ m ≠ 0 := pow_ne_zero m hg_ne
    have h1 : ((g : K) ^ m) ^ q = (g : K) ^ m ↔ ((g : K) ^ m) ^ (q - 1) = 1 := by
      have hq_eq : q = (q - 1) + 1 := by omega
      conv_lhs => rw [hq_eq, pow_succ]
      constructor
      · intro h
        exact mul_right_cancel₀ hpow_ne (by simpa using h)
      · intro h
        rw [h, one_mul]
    rw [h1, ← pow_mul]
    have h2 : (g : K) ^ (m * (q - 1)) = 1 ↔ g ^ (m * (q - 1)) = 1 := by
      constructor
      · intro h; exact Units.ext (by simpa using h)
      · intro h; simpa using congrArg (fun t : Kˣ => (t : K)) h
    rw [h2, ← orderOf_dvd_iff_pow_eq_one, hg_ord, ← hq3_sub, mul_comm m (q - 1)]
    exact Nat.mul_dvd_mul_iff_left (by omega : 0 < q - 1)
  have hg_not_F : (g : K) ∉ F := by
    intro h
    have h1 : (g : K) ^ 1 ∈ F := by simpa using h
    rw [pow_mem_F_iff] at h1
    have := Nat.le_of_dvd (by omega) h1
    omega
  -- Cardinality of F is q
  have hF_card : F.card = q := by
    let S : Finset K := (Finset.range (q - 1)).image (fun j => (g : K) ^ (j * n))
    have h0S : (0 : K) ∉ S := by
      simp only [S, Finset.mem_image, Finset.mem_range]
      rintro ⟨j, _, hj⟩
      exact pow_ne_zero _ hg_ne hj
    have hF_eq : F = insert (0 : K) S := by
      ext x
      simp only [Finset.mem_insert, S, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · right
          obtain ⟨m, rfl⟩ := hpow_surj x hx0
          set m' := m % (q ^ 3 - 1)
          have hm'_lt : m' < (q - 1) * n := by
            rw [hq3_sub]
            exact Nat.mod_lt m (by rw [← hq3_sub]; exact Nat.mul_pos (by omega) (by omega))
          have hpow_eq : (g : K) ^ m' = (g : K) ^ m := by
            have hgu : g ^ m' = g ^ m := by
              change g ^ (m % (q ^ 3 - 1)) = g ^ m
              rw [← hg_ord]
              exact pow_mod_orderOf g m
            simpa using congrArg (fun t : Kˣ => (t : K)) hgu
          rw [← hpow_eq] at hx ⊢
          rw [pow_mem_F_iff] at hx
          rcases hx with ⟨j, hj⟩
          refine ⟨j, ?_, by rw [hj, mul_comm j n]⟩
          have : n * j < n * (q - 1) := by linarith
          exact Nat.lt_of_mul_lt_mul_left this
      · rintro (rfl | ⟨j, _, rfl⟩)
        · exact zero_mem_F
        · rw [pow_mem_F_iff]
          exact dvd_mul_left n j
    have hS_inj : Set.InjOn (fun j : ℕ => (g : K) ^ (j * n)) ↑(Finset.range (q - 1)) := by
      intro j₁ hj₁ j₂ hj₂ hEq
      simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
      have hgu : g ^ (j₁ * n) = g ^ (j₂ * n) := Units.ext (by simpa using hEq)
      rw [pow_eq_pow_iff_modEq, hg_ord, ← hq3_sub] at hgu
      have h1 : j₁ * n < (q - 1) * n := Nat.mul_lt_mul_of_pos_right hj₁ (by omega)
      have h2 : j₂ * n < (q - 1) * n := Nat.mul_lt_mul_of_pos_right hj₂ (by omega)
      have heq_mul : j₁ * n = j₂ * n := by
        rwa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hgu
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) heq_mul
    rw [hF_eq, Finset.card_insert_of_notMem h0S, Finset.card_image_of_injOn hS_inj,
      Finset.card_range]
    omega
  -- 2-dimensional F-subspace V = {u + v * g | u, v ∈ F}
  let V : Finset K := (F ×ˢ F).image (fun p : K × K => p.1 + p.2 * (g : K))
  have mem_V : ∀ x : K, x ∈ V ↔ ∃ u ∈ F, ∃ v ∈ F, x = u + v * (g : K) := by
    intro x
    simp only [V, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨u, v, ⟨hu, hv⟩, rfl⟩; exact ⟨u, hu, v, hv, rfl⟩
    · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨u, v, ⟨hu, hv⟩, rfl⟩
  have zero_mem_V : (0 : K) ∈ V := by
    rw [mem_V]; exact ⟨0, zero_mem_F, 0, zero_mem_F, by ring⟩
  have one_mem_V : (1 : K) ∈ V := by
    rw [mem_V]; exact ⟨1, one_mem_F, 0, zero_mem_F, by ring⟩
  have add_mem_V : ∀ {x y : K}, x ∈ V → y ∈ V → x + y ∈ V := by
    intro x y hx hy
    rw [mem_V] at hx hy ⊢
    rcases hx with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
    rcases hy with ⟨u₂, hu₂, v₂, hv₂, rfl⟩
    exact ⟨u₁ + u₂, add_mem_F hu₁ hu₂, v₁ + v₂, add_mem_F hv₁ hv₂, by ring⟩
  have sub_mem_V : ∀ {x y : K}, x ∈ V → y ∈ V → x - y ∈ V := by
    intro x y hx hy
    rw [mem_V] at hx hy ⊢
    rcases hx with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
    rcases hy with ⟨u₂, hu₂, v₂, hv₂, rfl⟩
    exact ⟨u₁ - u₂, sub_mem_F hu₁ hu₂, v₁ - v₂, sub_mem_F hv₁ hv₂, by ring⟩
  have smul_mem_V : ∀ {c x : K}, c ∈ F → x ∈ V → c * x ∈ V := by
    intro c x hc hx
    rw [mem_V] at hx ⊢
    rcases hx with ⟨u, hu, v, hv, rfl⟩
    exact ⟨c * u, mul_mem_F hc hu, c * v, mul_mem_F hc hv, by ring⟩
  have hV_card_le : V.card ≤ q ^ 2 := by
    calc V.card ≤ (F ×ˢ F).card := Finset.card_image_le
      _ = F.card * F.card := Finset.card_product F F
      _ = q ^ 2 := by rw [hF_card, sq]
  have hg2_not_V : (g : K) ^ 2 ∉ V := by
    intro hg2
    have hpow_V : ∀ m : ℕ, (g : K) ^ m ∈ V := by
      intro m
      induction m with
      | zero => simpa using one_mem_V
      | succ m ih =>
        rw [mem_V] at ih
        rcases ih with ⟨u, hu, v, hv, hm⟩
        have hstep : (g : K) ^ (m + 1) = u * (g : K) + v * (g : K) ^ 2 := by
          rw [pow_succ, hm]; ring
        rw [hstep]
        have hug : u * (g : K) ∈ V := by
          rw [mem_V]; exact ⟨0, zero_mem_F, u, hu, by ring⟩
        exact add_mem_V hug (smul_mem_V hv hg2)
    have huniv : (Finset.univ : Finset K) ⊆ V := by
      intro x _
      by_cases hx0 : x = 0
      · subst hx0; exact zero_mem_V
      · obtain ⟨m, rfl⟩ := hpow_surj x hx0
        exact hpow_V m
    have hcard_le : q ^ 3 ≤ q ^ 2 := by
      calc q ^ 3 = (Finset.univ : Finset K).card := by rw [Finset.card_univ, hK_card]
        _ ≤ V.card := Finset.card_le_card huniv
        _ ≤ q ^ 2 := hV_card_le
    nlinarith
  -- Discrete log modulo n = q^2 + q + 1
  have hmod_iff : ∀ i j : ℕ,
      (i : ZMod n) = (j : ZMod n) ↔ ∃ c ∈ F, c ≠ 0 ∧ (g : K) ^ i = c * (g : K) ^ j := by
    intro i j
    constructor
    · intro hij
      rw [ZMod.natCast_eq_natCast_iff] at hij
      rcases le_total j i with hji | hij_le
      · have hdvd : n ∣ i - j := (Nat.modEq_iff_dvd' hji).mp hij.symm
        refine ⟨(g : K) ^ (i - j), (pow_mem_F_iff (i - j)).mpr hdvd,
          pow_ne_zero _ hg_ne, ?_⟩
        rw [← pow_add, Nat.sub_add_cancel hji]
      · have hdvd : n ∣ j - i := (Nat.modEq_iff_dvd' hij_le).mp hij
        refine ⟨((g : K) ^ (j - i))⁻¹, inv_mem_F ((pow_mem_F_iff (j - i)).mpr hdvd),
          inv_ne_zero (pow_ne_zero _ hg_ne), ?_⟩
        have hmul : (g : K) ^ (j - i) * (g : K) ^ i = (g : K) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hij_le]
        rw [← hmul, inv_mul_cancel_left₀ (pow_ne_zero _ hg_ne)]
    · rintro ⟨c, hcF, hc0, hEq⟩
      obtain ⟨r, rfl⟩ := hpow_surj c hc0
      have hr : n ∣ r := (pow_mem_F_iff r).mp hcF
      rw [← pow_add] at hEq
      have hgu : g ^ i = g ^ (r + j) := Units.ext (by simpa using hEq)
      rw [pow_eq_pow_iff_modEq, hg_ord, ← hq3_sub] at hgu
      have hmodn : i ≡ r + j [MOD n] := hgu.of_dvd (dvd_mul_left n (q - 1))
      rw [ZMod.natCast_eq_natCast_iff]
      have hr0 : r ≡ 0 [MOD n] := Nat.modEq_zero_iff_dvd.mpr hr
      have hrj : r + j ≡ j [MOD n] := by
        simpa using hr0.add_right j
      exact hmodn.trans hrj
  let dlog : K → ZMod n := fun x =>
    if hx : x = 0 then 0 else ((Classical.choose (hpow_surj x hx) : ℕ) : ZMod n)
  have dlog_pow : ∀ m : ℕ, dlog ((g : K) ^ m) = (m : ZMod n) := by
    intro m
    have hne : (g : K) ^ m ≠ 0 := pow_ne_zero m hg_ne
    simp only [dlog, hne, ↓reduceDIte]
    have hspec := Classical.choose_spec (hpow_surj ((g : K) ^ m) hne)
    exact (hmod_iff _ _).mpr ⟨1, one_mem_F, one_ne_zero, by simpa using hspec⟩
  have dlog_eq_iff : ∀ {x y : K}, x ≠ 0 → y ≠ 0 →
      (dlog x = dlog y ↔ ∃ c ∈ F, c ≠ 0 ∧ x = c * y) := by
    intro x y hx hy
    obtain ⟨i, rfl⟩ := hpow_surj x hx
    obtain ⟨j, rfl⟩ := hpow_surj y hy
    rw [dlog_pow, dlog_pow]
    exact hmod_iff i j
  have dlog_mul : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → dlog (x * y) = dlog x + dlog y := by
    intro x y hx hy
    obtain ⟨i, rfl⟩ := hpow_surj x hx
    obtain ⟨j, rfl⟩ := hpow_surj y hy
    rw [← pow_add, dlog_pow, dlog_pow, dlog_pow, Nat.cast_add]
  -- Construct L = {1} ∪ {w + g | w ∈ F} and A = dlog '' L
  let L : Finset K := insert (1 : K) (F.image (fun w => w + (g : K)))
  let A : Finset (ZMod n) := L.image dlog
  have hwg_ne : ∀ w ∈ F, w + (g : K) ≠ 0 := by
    intro w hw h0
    have : (g : K) = -w := eq_neg_of_add_eq_zero_right h0
    rw [this] at hg_not_F
    exact hg_not_F (neg_mem_F hw)
  have hL_ne : ∀ x ∈ L, x ≠ 0 := by
    intro x hx
    simp only [L, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | ⟨w, hw, rfl⟩
    · exact one_ne_zero
    · exact hwg_ne w hw
  have hL_V : ∀ x ∈ L, x ∈ V := by
    intro x hx
    simp only [L, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | ⟨w, hw, rfl⟩
    · exact one_mem_V
    · rw [mem_V]; exact ⟨w, hw, 1, one_mem_F, by ring⟩
  have h1_not_img : (1 : K) ∉ F.image (fun w => w + (g : K)) := by
    simp only [Finset.mem_image]
    rintro ⟨w, hw, hEq⟩
    have : (g : K) = 1 - w := eq_sub_of_add_eq' hEq
    rw [this] at hg_not_F
    exact hg_not_F (sub_mem_F one_mem_F hw)
  have hL_card : L.card = q + 1 := by
    rw [Finset.card_insert_of_notMem h1_not_img,
      Finset.card_image_of_injective F (add_left_injective (g : K)), hF_card]
  have hdlog_inj : Set.InjOn dlog ↑L := by
    intro x hx y hy hEq
    rw [Finset.mem_coe] at hx hy
    have hprop := (dlog_eq_iff (hL_ne x hx) (hL_ne y hy)).mp hEq
    rcases hprop with ⟨c, hcF, hc0, hxy⟩
    simp only [L, Finset.mem_insert, Finset.mem_image] at hx hy
    rcases hx with rfl | ⟨w₁, hw₁, rfl⟩ <;> rcases hy with rfl | ⟨w₂, hw₂, rfl⟩
    · rfl
    · exfalso
      have h1 : (g : K) = c⁻¹ - w₂ := by
        have h2 : c * (w₂ + (g : K)) = 1 := hxy.symm
        have h3 : w₂ + (g : K) = c⁻¹ := by
          calc w₂ + (g : K) = c⁻¹ * (c * (w₂ + (g : K))) := by rw [inv_mul_cancel_left₀ hc0]
            _ = c⁻¹ * 1 := by rw [h2]
            _ = c⁻¹ := mul_one _
        exact eq_sub_of_add_eq' h3
      rw [h1] at hg_not_F
      exact hg_not_F (sub_mem_F (inv_mem_F hcF) hw₂)
    · exfalso
      have h1 : (g : K) = c - w₁ := by
        have h2 : w₁ + (g : K) = c := by simpa using hxy
        exact eq_sub_of_add_eq' h2
      rw [h1] at hg_not_F
      exact hg_not_F (sub_mem_F hcF hw₁)
    · have hc1 : c = 1 := by
        by_contra hne
        have hsub0 : (1 : K) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        have hmul : (1 - c) * (g : K) = c * w₂ - w₁ := by
          linear_combination hxy
        have hg_eq : (g : K) = (1 - c)⁻¹ * (c * w₂ - w₁) := by
          rw [← hmul, inv_mul_cancel_left₀ hsub0]
        rw [hg_eq] at hg_not_F
        exact hg_not_F (mul_mem_F (inv_mem_F (sub_mem_F one_mem_F hcF))
          (sub_mem_F (mul_mem_F hcF hw₂) hw₁))
      rw [hc1, one_mul] at hxy
      exact hxy
  have hA_card : A.card = q + 1 := by
    rw [Finset.card_image_of_injOn hdlog_inj, hL_card]
  refine ⟨A, hA_card, ?_⟩
  -- Prove Sidon property via 2x2 determinant on V ∩ α⁻¹ V
  intro a ha b hb c hc d hd hsum
  by_cases hac : a = c
  · subst hac
    have hbd : b = d := add_left_cancel hsum
    subst hbd
    rfl
  · suffices hcb : c = b by
      subst hcb
      have had : a = d := by
        have : a + c = d + c := by simpa [add_comm] using hsum
        exact add_right_cancel this
      subst had
      exact Multiset.pair_comm a c
    by_contra hcb
    -- Obtain nonzero representatives in V
    have rep : ∀ t ∈ A, ∃ x ∈ V, x ≠ 0 ∧ dlog x = t := by
      intro t ht
      simp only [A, Finset.mem_image] at ht
      rcases ht with ⟨x, hxL, rfl⟩
      exact ⟨x, hL_V x hxL, hL_ne x hxL, rfl⟩
    obtain ⟨xa, hxaV, hxa0, hxa_log⟩ := rep a ha
    obtain ⟨xb, hxbV, hxb0, hxb_log⟩ := rep b hb
    obtain ⟨xc, hxcV, hxc0, hxc_log⟩ := rep c hc
    obtain ⟨xd, hxdV, hxd0, hxd_log⟩ := rep d hd
    set δ : ZMod n := a - c
    have hδ0 : δ ≠ 0 := sub_ne_zero.mpr hac
    have hδ_db : δ = d - b := by
      change a - c = d - b
      linear_combination hsum
    set α : K := (g : K) ^ δ.val
    have hα0 : α ≠ 0 := pow_ne_zero _ hg_ne
    have hα_log : dlog α = δ := by
      rw [dlog_pow, ZMod.natCast_zmod_val]
    have hα_not_F : α ∉ F := by
      intro hαF
      have hdvd : n ∣ δ.val := (pow_mem_F_iff δ.val).mp hαF
      have h0 : (δ.val : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff δ.val n).mpr hdvd
      rw [ZMod.natCast_zmod_val] at h0
      exact hδ0 h0
    have hαxcV : α * xc ∈ V := by
      have hlog : dlog (α * xc) = dlog xa := by
        rw [dlog_mul hα0 hxc0, hα_log, hxc_log, hxa_log]
        change a - c + c = a
        ring
      obtain ⟨lam, hlamF, _, hEq⟩ := (dlog_eq_iff (mul_ne_zero hα0 hxc0) hxa0).mp hlog
      rw [hEq]
      exact smul_mem_V hlamF hxaV
    have hαxbV : α * xb ∈ V := by
      have hlog : dlog (α * xb) = dlog xd := by
        rw [dlog_mul hα0 hxb0, hα_log, hxb_log, hxd_log, hδ_db]
        ring
      obtain ⟨lam, hlamF, _, hEq⟩ := (dlog_eq_iff (mul_ne_zero hα0 hxb0) hxd0).mp hlog
      rw [hEq]
      exact smul_mem_V hlamF hxdV
    -- Write xc, xb in the basis {1, g} over F
    rcases (mem_V xc).mp hxcV with ⟨u₁, hu₁, v₁, hv₁, hxc_eq⟩
    rcases (mem_V xb).mp hxbV with ⟨u₂, hu₂, v₂, hv₂, hxb_eq⟩
    set Δ : K := u₁ * v₂ - u₂ * v₁
    have hΔF : Δ ∈ F := sub_mem_F (mul_mem_F hu₁ hv₂) (mul_mem_F hu₂ hv₁)
    have hΔ0 : Δ ≠ 0 := by
      intro h0
      have hrel : u₁ * v₂ = u₂ * v₁ := sub_eq_zero.mp h0
      have hprop : ∃ t ∈ F, t ≠ 0 ∧ xb = t * xc := by
        by_cases hv1 : v₁ = 0
        · have hu1 : u₁ ≠ 0 := by
            intro hu10
            apply hxc0
            rw [hxc_eq, hu10, hv1]; ring
          have hv2 : v₂ = 0 := by
            have : u₁ * v₂ = 0 := by rw [hrel, hv1, mul_zero]
            exact (mul_eq_zero.mp this).resolve_left hu1
          refine ⟨u₂ * u₁⁻¹, mul_mem_F hu₂ (inv_mem_F hu₁), ?_, ?_⟩
          · intro ht0
            apply hxb0
            have hu2 : u₂ = 0 := by
              have := mul_eq_zero.mp ht0
              exact this.resolve_right (inv_ne_zero hu1)
            rw [hxb_eq, hu2, hv2]; ring
          · rw [hxb_eq, hxc_eq, hv1, hv2]
            field_simp [hu1]
            ring
        · refine ⟨v₂ * v₁⁻¹, mul_mem_F hv₂ (inv_mem_F hv₁), ?_, ?_⟩
          · intro ht0
            have hv2 : v₂ = 0 := (mul_eq_zero.mp ht0).resolve_right (inv_ne_zero hv1)
            have hu2 : u₂ = 0 := by
              have : u₂ * v₁ = 0 := by rw [← hrel, hv2, mul_zero]
              exact (mul_eq_zero.mp this).resolve_right hv1
            apply hxb0
            rw [hxb_eq, hu2, hv2]; ring
          · rw [hxb_eq, hxc_eq]
            field_simp [hv1]
            linear_combination -hrel
      have hlog_eq : dlog xb = dlog xc := (dlog_eq_iff hxb0 hxc0).mpr hprop
      rw [hxb_log, hxc_log] at hlog_eq
      exact hcb hlog_eq.symm
    -- Express α and α * g as F-linear combinations of α * xc and α * xb
    have hα_eq : α = (Δ⁻¹ * v₂) * (α * xc) - (Δ⁻¹ * v₁) * (α * xb) := by
      rw [hxc_eq, hxb_eq]
      have hΔ_def : Δ = u₁ * v₂ - u₂ * v₁ := rfl
      field_simp [hΔ0]
      rw [hΔ_def]
      ring
    have hαg_eq : α * (g : K) = (Δ⁻¹ * (-u₂)) * (α * xc) + (Δ⁻¹ * u₁) * (α * xb) := by
      rw [hxc_eq, hxb_eq]
      have hΔ_def : Δ = u₁ * v₂ - u₂ * v₁ := rfl
      field_simp [hΔ0]
      rw [hΔ_def]
      ring
    have hαV : α ∈ V := by
      rw [hα_eq]
      exact sub_mem_V (smul_mem_V (mul_mem_F (inv_mem_F hΔF) hv₂) hαxcV)
        (smul_mem_V (mul_mem_F (inv_mem_F hΔF) hv₁) hαxbV)
    have hαgV : α * (g : K) ∈ V := by
      rw [hαg_eq]
      exact add_mem_V (smul_mem_V (mul_mem_F (inv_mem_F hΔF) (neg_mem_F hu₂)) hαxcV)
        (smul_mem_V (mul_mem_F (inv_mem_F hΔF) hu₁) hαxbV)
    rcases (mem_V α).mp hαV with ⟨r, hrF, s, hsF, hα_rs⟩
    have hs0 : s ≠ 0 := by
      intro hs0
      apply hα_not_F
      rw [hα_rs, hs0, zero_mul, add_zero]
      exact hrF
    have hsg2V : s * (g : K) ^ 2 ∈ V := by
      have heq : s * (g : K) ^ 2 = α * (g : K) - r * (g : K) := by
        rw [hα_rs]; ring
      rw [heq]
      have hrgV : r * (g : K) ∈ V := by
        rw [mem_V]; exact ⟨0, zero_mem_F, r, hrF, by ring⟩
      exact sub_mem_V hαgV hrgV
    have hg2V : (g : K) ^ 2 ∈ V := by
      have heq : (g : K) ^ 2 = s⁻¹ * (s * (g : K) ^ 2) := by
        rw [inv_mul_cancel_left₀ hs0]
      rw [heq]
      exact smul_mem_V (inv_mem_F hsF) hsg2V
    exact hg2_not_V hg2V

end Conjectures.Goldbach.R32SidonSingerAux

theorem Conjectures.Goldbach.R32SidonSinger : (by
    classical
    exact ∀ (q : ℕ), (∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ q = p ^ k) →
      ∃ A : Finset (ZMod (q ^ 2 + q + 1)), A.card = q + 1 ∧
        ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
          Multiset.ofList [a, b] = Multiset.ofList [c, d]) := by
  intro q hq
  rcases hq with ⟨p, k, hp, hk, rfl⟩
  exact Conjectures.Goldbach.R32SidonSingerAux.singer_exists p k hp hk
