import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace E66DigitCosetShortWindowAux

private lemma mod_pow_succ_eq (y q m : ℕ) (hq : 0 < q) :
    y % q ^ (m + 1) = q ^ m * ((y / q ^ m) % q) + y % q ^ m := by
  have hqm : 0 < q ^ m := Nat.pow_pos hq
  have h1 : y = q ^ m * (y / q ^ m) + y % q ^ m := (Nat.div_add_mod y (q ^ m)).symm
  have h2 : y / q ^ m = q * ((y / q ^ m) / q) + (y / q ^ m) % q :=
    (Nat.div_add_mod (y / q ^ m) q).symm
  have h3 : y = q ^ (m + 1) * ((y / q ^ m) / q) + (q ^ m * ((y / q ^ m) % q) + y % q ^ m) := by
    calc y = q ^ m * (q * ((y / q ^ m) / q) + (y / q ^ m) % q) + y % q ^ m := by rw [← h2, ← h1]
      _ = (q ^ m * q) * ((y / q ^ m) / q) + (q ^ m * ((y / q ^ m) % q) + y % q ^ m) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
      _ = q ^ (m + 1) * ((y / q ^ m) / q) + (q ^ m * ((y / q ^ m) % q) + y % q ^ m) := by
          rw [Nat.pow_succ]
  have hlt1 : (y / q ^ m) % q < q := Nat.mod_lt _ hq
  have hlt2 : y % q ^ m < q ^ m := Nat.mod_lt _ hqm
  have hlt : q ^ m * ((y / q ^ m) % q) + y % q ^ m < q ^ (m + 1) := by
    have hle : (y / q ^ m) % q + 1 ≤ q := hlt1
    calc q ^ m * ((y / q ^ m) % q) + y % q ^ m
        < q ^ m * ((y / q ^ m) % q) + q ^ m := Nat.add_lt_add_left hlt2 _
      _ = q ^ m * ((y / q ^ m) % q + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ q ^ m * q := Nat.mul_le_mul_left _ hle
      _ = q ^ (m + 1) := (Nat.pow_succ q m).symm
  conv_lhs => rw [h3]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma div_eq_of_mem_Ico_mul {y k M : ℕ} (hM : 0 < M)
    (hy : y ∈ Finset.Ico (k * M) ((k + 1) * M)) : y / M = k := by
  rcases Finset.mem_Ico.mp hy with ⟨hlo, hhi⟩
  have h1 : k ≤ y / M := (Nat.le_div_iff_mul_le hM).mpr hlo
  have h2 : y / M < k + 1 := (Nat.div_lt_iff_lt_mul hM).mpr hhi
  omega

private lemma fiber_card_le (p h d k : ℕ) (hp : 2 ≤ p) (hh : 0 < h)
    (v : Fin d → ZMod p) :
    ((Finset.Ico (k * (p * h) ^ d) ((k + 1) * (p * h) ^ d)).filter
      (fun y => (fun i : Fin d => ((y / (p * h) ^ i.val : ℕ) : ZMod p)) = v)).card ≤ h ^ d := by
  classical
  set q := p * h
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := Nat.mul_pos hp_pos hh
  have hqd_pos : 0 < q ^ d := Nat.pow_pos hq_pos
  let F := (Finset.Ico (k * q ^ d) ((k + 1) * q ^ d)).filter
    (fun y => (fun i : Fin d => ((y / q ^ i.val : ℕ) : ZMod p)) = v)
  let phi : ℕ → (Fin d → Fin h) := fun y i =>
    ⟨((y / q ^ i.val) % q) / p,
      Nat.div_lt_of_lt_mul (Nat.mod_lt _ hq_pos)⟩
  have hinj : Set.InjOn phi (F : Set ℕ) := by
    intro y₁ hy₁ y₂ hy₂ hphi
    rcases Finset.mem_filter.mp hy₁ with ⟨hI₁, hv₁⟩
    rcases Finset.mem_filter.mp hy₂ with ⟨hI₂, hv₂⟩
    have hmod_eq : ∀ m ≤ d, y₁ % q ^ m = y₂ % q ^ m := by
      intro m
      induction m with
      | zero => intro _; simp [Nat.mod_one]
      | succ m ih =>
        intro hm
        have hm_lt : m < d := hm
        let i : Fin d := ⟨m, hm_lt⟩
        have hcast : ((y₁ / q ^ m : ℕ) : ZMod p) = ((y₂ / q ^ m : ℕ) : ZMod p) := by
          have h1 := congrFun hv₁ i
          have h2 := congrFun hv₂ i
          exact h1.trans h2.symm
        have hmod_p : (y₁ / q ^ m) % p = (y₂ / q ^ m) % p :=
          (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
        have hmod_qp1 : ((y₁ / q ^ m) % q) % p = (y₁ / q ^ m) % p :=
          Nat.mod_mod_of_dvd _ (dvd_mul_right p h)
        have hmod_qp2 : ((y₂ / q ^ m) % q) % p = (y₂ / q ^ m) % p :=
          Nat.mod_mod_of_dvd _ (dvd_mul_right p h)
        have hdiv_p : ((y₁ / q ^ m) % q) / p = ((y₂ / q ^ m) % q) / p := by
          have h1 := congrArg Fin.val (congrFun hphi i)
          exact h1
        have hdigit : (y₁ / q ^ m) % q = (y₂ / q ^ m) % q := by
          calc (y₁ / q ^ m) % q
              = p * (((y₁ / q ^ m) % q) / p) + ((y₁ / q ^ m) % q) % p := (Nat.div_add_mod _ p).symm
            _ = p * (((y₂ / q ^ m) % q) / p) + ((y₂ / q ^ m) % q) % p := by
                rw [hdiv_p, hmod_qp1, hmod_qp2, hmod_p]
            _ = (y₂ / q ^ m) % q := Nat.div_add_mod _ p
        rw [mod_pow_succ_eq y₁ q m hq_pos, mod_pow_succ_eq y₂ q m hq_pos,
          hdigit, ih (Nat.le_of_succ_le hm)]
    have hdiv1 : y₁ / q ^ d = k := div_eq_of_mem_Ico_mul hqd_pos hI₁
    have hdiv2 : y₂ / q ^ d = k := div_eq_of_mem_Ico_mul hqd_pos hI₂
    calc y₁ = q ^ d * (y₁ / q ^ d) + y₁ % q ^ d := (Nat.div_add_mod y₁ (q ^ d)).symm
      _ = q ^ d * (y₂ / q ^ d) + y₂ % q ^ d := by rw [hdiv1, hdiv2, hmod_eq d le_rfl]
      _ = y₂ := Nat.div_add_mod y₂ (q ^ d)
  have hcard : F.card ≤ (Finset.univ : Finset (Fin d → Fin h)).card :=
    Finset.card_le_card_of_injOn phi (fun _ _ => Finset.mem_univ _) hinj
  simpa [Fintype.card_pi, Fintype.card_fin] using hcard

private lemma main_bound (p h d K a b t : ℕ) (S : ℕ → Finset (Fin d → ZMod p))
    (hp : 2 ≤ p) (hh : 0 < h) (hb : b ≤ a + (p * h) ^ d) (hS : ∀ k, (S k).card ≤ K) :
    ((Finset.Ico a b).filter (fun x =>
      (fun i : Fin d => (((x + t) / (p * h) ^ i.val : ℕ) : ZMod p)) ∈
        S ((x + t) / (p * h) ^ d))).card ≤ 2 * h ^ d * K := by
  classical
  set q := p * h
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := Nat.mul_pos hp_pos hh
  have hqd_pos : 0 < q ^ d := Nat.pow_pos hq_pos
  let low : ℕ → (Fin d → ZMod p) := fun y i => ((y / q ^ i.val : ℕ) : ZMod p)
  let A := (Finset.Ico a b).filter (fun x => low (x + t) ∈ S ((x + t) / q ^ d))
  let Y := (Finset.Ico (a + t) (b + t)).filter (fun y => low y ∈ S (y / q ^ d))
  have hAY : A.card ≤ Y.card := by
    refine Finset.card_le_card_of_injOn (fun x => x + t) (fun x hx => ?_) (fun x₁ _ x₂ _ heq => by dsimp only at heq; omega)
    rcases Finset.mem_filter.mp hx with ⟨hI, hmem⟩
    rcases Finset.mem_Ico.mp hI with ⟨hlo, hhi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩, hmem⟩
  let k₀ := (a + t) / q ^ d
  let fiber (k : ℕ) (v : Fin d → ZMod p) : Finset ℕ :=
    (Finset.Ico (k * q ^ d) ((k + 1) * q ^ d)).filter (fun y => low y = v)
  have hY_sub : Y ⊆ ((S k₀).biUnion (fiber k₀)) ∪ ((S (k₀ + 1)).biUnion (fiber (k₀ + 1))) := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hI, hmem⟩
    rcases Finset.mem_Ico.mp hI with ⟨hlo, hhi⟩
    have hk₀_le : k₀ * q ^ d ≤ a + t := Nat.div_mul_le_self (a + t) (q ^ d)
    have hat_lt : a + t < (k₀ + 1) * q ^ d := by
      have h1 : (a + t) / q ^ d < k₀ + 1 := Nat.lt_succ_self k₀
      exact (Nat.div_lt_iff_lt_mul hqd_pos).mp h1
    have hy_lt : y < (k₀ + 2) * q ^ d := by
      calc y < b + t := hhi
        _ ≤ a + q ^ d + t := by omega
        _ = (a + t) + q ^ d := by omega
        _ < (k₀ + 1) * q ^ d + q ^ d := Nat.add_lt_add_right hat_lt _
        _ = (k₀ + 2) * q ^ d := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_assoc, ← Nat.two_mul]
    by_cases hsplit : y < (k₀ + 1) * q ^ d
    · have hyI : y ∈ Finset.Ico (k₀ * q ^ d) ((k₀ + 1) * q ^ d) :=
        Finset.mem_Ico.mpr ⟨le_trans hk₀_le hlo, hsplit⟩
      have hdiv : y / q ^ d = k₀ := div_eq_of_mem_Ico_mul hqd_pos hyI
      rw [hdiv] at hmem
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨low y, hmem, Finset.mem_filter.mpr ⟨hyI, rfl⟩⟩)
    · have hyI : y ∈ Finset.Ico ((k₀ + 1) * q ^ d) ((k₀ + 1 + 1) * q ^ d) :=
        Finset.mem_Ico.mpr ⟨Nat.le_of_not_lt hsplit, hy_lt⟩
      have hdiv : y / q ^ d = k₀ + 1 := div_eq_of_mem_Ico_mul hqd_pos hyI
      rw [hdiv] at hmem
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨low y, hmem, Finset.mem_filter.mpr ⟨hyI, rfl⟩⟩)
  have hchunk : ∀ k, ((S k).biUnion (fiber k)).card ≤ K * h ^ d := by
    intro k
    calc ((S k).biUnion (fiber k)).card
        ≤ ∑ v ∈ S k, (fiber k v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ S k, h ^ d := Finset.sum_le_sum (fun v _ => fiber_card_le p h d k hp hh v)
      _ = (S k).card * h ^ d := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ K * h ^ d := Nat.mul_le_mul_right _ (hS k)
  calc A.card ≤ Y.card := hAY
    _ ≤ (((S k₀).biUnion (fiber k₀)) ∪ ((S (k₀ + 1)).biUnion (fiber (k₀ + 1)))).card :=
        Finset.card_le_card hY_sub
    _ ≤ ((S k₀).biUnion (fiber k₀)).card + ((S (k₀ + 1)).biUnion (fiber (k₀ + 1))).card :=
        Finset.card_union_le _ _
    _ ≤ K * h ^ d + K * h ^ d := Nat.add_le_add (hchunk k₀) (hchunk (k₀ + 1))
    _ = 2 * h ^ d * K := by
        rw [← Nat.two_mul, Nat.mul_assoc, Nat.mul_comm K (h ^ d), ← Nat.mul_assoc]

end E66DigitCosetShortWindowAux


theorem Conjectures.Erdos.E66DigitCosetShortWindow : (by
  classical
  exact ∀ (p h d K a b t : ℕ) (S : ℕ → Finset (Fin d → ZMod p)),
    2 ≤ p → 0 < h → b ≤ a + (p * h) ^ d → (∀ k, (S k).card ≤ K) →
    let low := fun (x : ℕ) (i : Fin d) =>
      ((x / (p * h) ^ i.val : ℕ) : ZMod p)
    ((Finset.Ico a b).filter (fun x =>
      low (x + t) ∈ S ((x + t) / (p * h) ^ d))).card ≤ 2 * h ^ d * K) := by
  intro p h d K a b t S hp hh hb hS low
  exact E66DigitCosetShortWindowAux.main_bound p h d K a b t S hp hh hb hS
