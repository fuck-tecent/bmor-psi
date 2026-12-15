import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

namespace RankCert

def trial (p d : ℕ) : Bool := Nat.gcd p (Nat.factorial d) == 1

def small (p : ℕ) := trial p (min (p-1) 60)
def big (q : ℕ) := trial q 3334
def diff (p i : ℕ) := 11110046 + 2*i - p
def fee (p i : ℕ) := Nat.dist i (p % 529) * 529 + i

def allB (f : ℕ → Bool) (s : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f (s+n) && allB f s n

def countB (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => countB f n + if f n then 1 else 0

def eligible (p : ℕ) := decide (3 ≤ p) && small p && big (11111100-p)

def label (i : ℕ) := (0xe1de7de7d84183fa49c5b41b419e7162fa3d62bc41827dab40fe5d61f40940782962381520b2093fba39617821e7d1fde4bc611f76111f360d80f8231eba311e7607c5fe7d5fbe7de593fd1dfc258333f58053f1e7dc31a215e7e7d1d3a1f1cf3e5a13e353df5f3e2f1cd3d71c9c113d1e7d1c1e57c079fd5dbbe97f79f5bfb9ef1bb7ed1b77ebe6b1b11af3c77e13cb9f75d15cfcc75cbe277cf5d53b9e3b7db3b39eb5c97d3d211a51a35bf9e3c2fbb9199e215b33ad7cd3a97c9c0b9d93a1e099c71917bb18dde7de55ad5abdfd5a7bf51857c359fdd3dff59917fdb75937b517b397be159538fbcf17538bdc716fbcbbc3bdd9a99ad79f79d377ddb37337136d167bb758f161d2b9a3d8d78b78d15d15bdbde17581577151d79e7d989d8b98599bcfb56598fb99e7d14bb9335b359b8d35535f13d757139137d87779e7dd81773977b9b76d347d6955dcb9b6555796bb89551b5d13333b76133733d971dd5125335dc975174fd3fb6f95f52f32b95911b11975574b329b7b115b57d85d0f31de7d95510f10d74594d107949b3f1019437370fbc9dd01b51b29313ce372752952792b71faf1cebb1551bcf1305515301511d3db472f950950b0f10ef2f55030e94ff0e50e394f0df713517b039352ef0d392fb232e7d13d2d9259232e34fd91d2dd6f1c832d7709b2d6fd4ebd4f6f79076fb0c70c5b1b0c10bf8f9d03905d554d58efda36d96df2cf6d30b50b34e12c5d1f8e96cd0addf38f56c54cf0a74cdaf34c72bd0a34c12a54bd2b38db09d8dd2ab69d097095cb52a1ae5a99aed8e16bb6b98c34b1ac1e7db1108b0898bf8cb083ae7acf4a92952934a307f28d49dcf78a58bd28389fab58adad9287ce50712814936a36a106d06b6ade7d89ba9706706548b061277869abd48147fa6326ba7fa93c73059a9f26905326568568325f67f66504f679aa9049c6d85dc91259257a7b047251043469cb3a6f03d03ba7524ba85463a8145545da67035883241449e7d02fc89a5702b02923b025239871445233aab44f22dcbb21d44385f43fa8b01f01d65365b01764d65542d64701301164100d859c7785322385163d00ba61007005003427425c95649 >>> (12*i)) % 4096
def win (p : ℕ) := (0xffffffffffffe07fffff6dbffffffffffffffdffffde070fffffffffffff7c3fffffffffffffffff69fffffdcefffff72ffffffff6afffffd99ffe10fffff563ffffffffffffffd90ffffffffff60187ffffffffff2afffffffffffff62d8affffffffff5a3ffffd26607fffffffffd235cbfffffffffd59fffff5f7ffffffffffff807fffffff2e3ffffffffffffffffffffffffd5e547ff4f912ffd3bfffffffd54fffffffffffffffffd35ffffffffffffffffffffffcbbfffff31ffffffffffffffffff480eefffffffffffffffffcd5583fffffffffda12bfffffffffffff35bff447ffffffffffff2f501fffff53bff1efffffcf3fffff3dbffffc723f7ffffffffffffffffffffffffffffffff6b7ffffffffffff08533ffc96103ffffffffffffffffffffffffd02fffffffc01ffc48fffffffc2efffff337ffffffffffff037ff167ffffc4affffffffffffdef793ff82bfffffffffffffffffffffffffffffe03fffffffffffffffffdd7673fffffffffdddffffffffffffffffffffffdc7fffff64fff70bffffffffffff6f3ffffd85ffffffffffffdbffffffffd78ffd6efffffffffffffff5d7ff5c3fffffff5bffffffffffd9b58fffffffffffffffffffffffffffffffff4e14bfffff523ffffd45ffd2ffffffffffffffff457ffffffffffff47ffffffffffd32fffffffd2dfffff44fffffd00ffffffffff3b7fffffff41ffffffffffffffffffffccaffcfffffff363fffffff307ffffcf5ffc8afffffffffffffff377fffffffffffffffff294f7ffc92fffff21094ffffffffffffc74ffffffffff20fffffffffffffffc8cffc60fffffffc76ffffffffff0904cffffffffff15fffffc9319fff16bfffffff073ffffc3affc3816fff117ffffc3cfffff0fffffffff0d7ff17407ffffffffff0b7ffffffffffffffe0bffffffffffffe05ffdf5fffffffde7fffffffffffffffffdd674bffffffffffff73fffffffffffffffffffffffffdc1fffff6c1bdfffff6efff693fffffff677fffffffffd92ffffffffffffffffffff63ffffffffffffffffffffffffffffffd6cffd6dfffff57ffffffff53fffffffffffff533ffffd52ffd50fffffffffffffff4e7ffffd27fffff4c3ffffffffffff47bffffd1bffd0efffff3850affd08fffff417ffffffffffffffcdcfffff367ff3e7ffffcd434fffffcd0fffffffffffffffffffffffff314bcffffffffffffcbeffcaafffff2e7ffffcaefffffffc91ffc9b277fffffffffffffffff21bfffffff23bff21c79fffffffffffffffffc75fffffffc7afffff1dfff1a3fffffffffffffffffffffffffff0cffffffffffffffffffffc27fffffffc61ffffffffff07849ffc0efffff0300afffffffffffffffffe0d833ffffffffffff773fffffffffdfb80bff7a5f3ffffffffffffdf9fffff7abfffffffffddafffffffffffffff6fbfffffffffdb96dffffffffffdb2fffff69bfffffff68bff6a996ffd94fffff60ffffffff637ffffd7bfffffffffffffffffffffffff5ad6afffffffffffffffffd5c577fffffffffffffffffffd3dfffff4ebffffd37ffffffffffffd2affffffffff50518ffd22487ff45fffffd0bfffffffffffffff413fffffffffffffffff3f3fffffff3e3ffffffffffff37ffffffffffccbffffffffffffcc9313ff31bffffcceffffffffffffffffffff2dbffffcb7fffff2d3ffffcadfffffffca9ffffffffff2408fffffffffffffc6affffffffff1b86dffc99fffffffffffffffffffffffffffc5314bff143ffffc4dffffffffffffffffffffffc4fffffffffff063ffffc15067ffffc16ffc0004fffffc10ffc09fffffffffffffff81bff813fffffff7ebff7fbfffffff7d3ffffdedffdebfffff797ffffffffffff78bfffffff733ffffffffffff757ffffffffffff703ffffda9ffdaf6bbff6b1a3ffffffffff67bffffffffffff663ffffd89623ff61bfffffff60bffffd7fffd775f3ff58bffffffffffffffd57ffffffffff55bfffffffffffffffffffd4dfffffffd34fffff4c7ffffd2effffffffffffffffffffffffffffffffffffffff477ffffcfb3ebffffffffffff3d3ff378f1ffceffffff3a8ebfffff39bff390d1ffffffffffffffffffff323fffffffffcb1ffffffffffffcbafffff2a0a6fffff293ffffca1ffc9fffffffffffffc8dfffffffc82fffff1ffffffc7cffffffffff1bffffffff193fffffffffc5f17bffffffffffffffffffffffffc41fffff0e7ffffc36fffffffc37fffff08fffffc31ffc2607fff077fffffffffffffffffffc14fffff00c02ffffffffff82608ffffffffff803ffffdfd7f3fffffffffddf7dbffffddbffdd9ffffffffffffdd0fffff737fffffff727ffffdc6fffff6c7ff6cfffffffffffffffda8fffff697ffffd97ffd95fffffffd91ffffffffff5e7fffffff5dbff5cfffffffffffffffffffffff5a7ff59d66ffd65fffffffffffffff50fff51d46ffd44fffffffffffffff4dbfffffffffd284afff4a524ffffffffff47116ffffffffffffd10ffffffffff3fbffffffffffffffcf2ffcf0fffffffcecffce7fffff36ffffffff35fff34bffffccffffff333fffffff2d7fffffffffcb0fffffffca3ffffffffff27bfffffff26bffffca0ffc95ffffffffffffc81203ffffc7dfffff1cfff1e070ffffffffff18bffffffffffff17056ffc54fffff147ffffc4711bffffc43fffff0effffffffffc32fffff0a828fffff097ffffc22ffffffffff02fffffc20ffffffffffffffffffff7e1f7ffffffffffffdf1fffff7bbff7b3fffffff7a3ff79bfffffff77bffffffffffff74fff745caffdc8fffffffdc4fffff6ebff6e3ffffdb56d3fffffffffda067ffffffffffd9afffffffd8effd8cfffffffd84fffff5fbff5ebffffd74fffff5c7fffffff593ffffd61ffd5b56bfffffffffd55fffff527ffffffffffffffd42ffd404ffff4b3ffffffffffffffd25ffffffffff46919ffd14fffff4350cfffff427ffffd06fffff40ffffffffffce93a3ffffce5ffce338bff383ffffffffffff36bffffffffffff30cc2ffcc02fffffffffffcb32cbffffcacfffff29fff28bffffc9cfffff26097ffffffffff22488fffff217ff1fbffffffffffffffc71ffc6c1afff19865ffc63fffffffc58fffff157ff13bffffc4b113ff10bffffc3e0f7ffffc34fffff0bfff0b02bffc29fffff06c1afffff05fff04811ffc0f023ff01805013ff >>> (10*(p/2))) % 1024

def radius (p : ℕ) := if win p < 529 then Nat.dist (win p) (p % 529) else 529
def low (p : ℕ) := p % 529 - radius p
def high (p : ℕ) := min 529 (p % 529 + radius p + 1)

def valid (p : ℕ) := decide (win p < 529) && (label (win p) == p) && big (diff p (win p))

def cmp (p i : ℕ) := decide (label i ≤ p) || !big (diff p i) ||
  (decide (win p < 529) && decide (fee p (win p) < fee p i))

def check (p : ℕ) := !small p ||
  ((decide (529 ≤ win p) || valid p) && allB (cmp p) (low p) (high p - low p))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem computed : allB check 3 3706 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem rankCount : countB eligible 3710 = 185 := by decide +kernel

theorem finalLabel : label 527 = 3709 := by decide +kernel

theorem all_spec (f : ℕ → Bool) (s n : ℕ) (h : allB f s n = true)
    (i : ℕ) (hl : s ≤ i) (hr : i < s+n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allB, Bool.and_eq_true] at h
    by_cases he : i = s+n
    · rw [he]
      exact h.1
    · exact ih h.2 (by omega)

theorem count_spec (f : ℕ → Bool) (n : ℕ) :
    ((Finset.range n).filter (fun p => f p = true)).card = countB f n := by
  induction n with
  | zero => simp [countB]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, countB]
    have h : n ∉ (Finset.range n).filter (fun p => f p = true) := by simp
    split
    · rw [Finset.card_insert_of_notMem h, ih]
    · simp [ih]

theorem trial_spec {p d : ℕ} (hp : 2 ≤ p) (hd : d < p)
    (hc : d = p-1 ∨ p < (d+1)^2) : trial p d = true ↔ Nat.Prime p := by
  rw [trial, beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one]
  refine ⟨fun h => ?_, fun h => h.coprime_factorial_of_lt hd⟩
  have hm := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp h
  rcases hc with he | he
  · have := Nat.minFac_le (by omega : 0 < p)
    exact Nat.prime_def_minFac.mpr ⟨hp, by omega⟩
  · by_contra hn
    have hlt := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    exact (Nat.not_le_of_gt he) ((Nat.pow_le_pow_left hm 2).trans hlt)

theorem small_spec {p : ℕ} (hp : 3 ≤ p) (hu : p ≤ 3709) :
    small p = true ↔ Nat.Prime p := by
  apply trial_spec (by omega) (by omega)
  by_cases h : p-1 ≤ 60
  · exact Or.inl (min_eq_left h)
  · rw [min_eq_right (by omega : 60 ≤ p-1)]
    right
    omega

theorem big_spec {q : ℕ} (hl : 3334 < q) (hu : q ≤ 11111102) :
    big q = true ↔ Nat.Prime q := by
  exact trial_spec (by omega) hl (Or.inr (by omega))

theorem forced (cert : allB check 3 3706 = true)
    {p i : ℕ} (hp : 3 ≤ p) (hprime : Nat.Prime p) (hcut : p < 3709)
    (hi : i < 529) (hq : Nat.Prime (diff p i)) (he : p < label i) :
    win p < 529 ∧ label (win p) = p ∧ Nat.Prime (diff p (win p)) ∧
      fee p (win p) < fee p i := by
  have hc := all_spec check 3 3706 cert p hp hcut
  have hs := (small_spec hp (by omega)).mpr hprime
  simp only [check, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at hc
  have ht : win p < 529 ∧ fee p (win p) < fee p i := by
    by_cases h : low p ≤ i ∧ i < high p
    · have hh := all_spec (cmp p) (low p) (high p - low p) hc.2 i h.1 (by omega)
      have hq' := (big_spec (q := diff p i) (by unfold diff; omega)
        (by unfold diff; omega)).mpr hq
      simpa only [cmp, decide_eq_false (Nat.not_le.mpr he), hq', Bool.not_true,
        Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] using hh
    · unfold low high radius at h
      by_cases hw : win p < 529
      · rw [ite_eq_left hw] at h
        refine ⟨hw, ?_⟩
        unfold fee Nat.dist at *
        omega
      · rw [ite_eq_right hw] at h
        have hr := Nat.mod_lt p (by decide : 0 < 529)
        omega
  have hv := hc.1.resolve_left (Nat.not_le.mpr ht.1)
  simp only [valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  exact ⟨ht.1, hv.1.2, (big_spec (by unfold diff; omega) (by unfold diff; omega)).mp hv.2, ht.2⟩

def choices (i : ℕ) : Finset ℕ :=
  ((Finset.Icc 3 12167).filter Nat.Prime).filter (fun p => Nat.Prime (diff p i))

theorem mem_choices {i p : ℕ} : p ∈ choices i ↔
    ((3 ≤ p ∧ p ≤ 12167) ∧ Nat.Prime p) ∧ Nat.Prime (diff p i) := by
  simp only [choices, Finset.mem_filter, Finset.mem_Icc]

-- If a row got a label below its certified bound, the certified winner
-- would have to receive an even smaller label, violating its own bound.
theorem lower (f : ℕ → ℕ) (inj : Set.InjOn f (↑(Finset.range 529) : Set ℕ))
    (legal : ∀ i < 529, f i ∈ choices i)
    (stable : ∀ i < 529, ∀ p ∈ choices i, p < f i →
      ∃ j < 529, f j = p ∧ fee p j < fee p i) :
    3709 ≤ f 527 := by
  have descent (p : ℕ) : ∀ i < 529, f i = p → p < 3709 → p < label i → False := by
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro i hi he hcut hlt
      have h := legal i hi
      rw [he, mem_choices] at h
      obtain ⟨hw, hl, hq, hc⟩ := forced computed h.1.1.1 h.1.2 hcut hi h.2 hlt
      have hu : ∀ a b : ℕ, a < 529 → b < 529 → f a = f b → a = b :=
        fun _ _ ha hb => inj (Finset.mem_range.mpr ha) (Finset.mem_range.mpr hb)
      rcases lt_trichotomy (f (win p)) p with lt | eq | gt
      · exact ih _ lt _ hw rfl (lt.trans hcut) (lt.trans_eq hl.symm)
      · have heq := hu _ _ hw hi (eq.trans he.symm)
        rw [heq] at hc
        exact absurd hc (lt_irrefl _)
      · obtain ⟨j, hj, hjp, hbetter⟩ :=
          stable (win p) hw p (mem_choices.mpr ⟨h.1,hq⟩) gt
        have heq := hu _ _ hj hi (hjp.trans he.symm)
        rw [heq] at hbetter
        exact absurd hbetter (not_lt.mpr hc.le)
  exact le_of_not_gt fun ht => descent _ 527 (by decide) rfl ht (ht.trans_eq finalLabel.symm)

theorem rankLower {a : ℕ} (ha : 3709 ≤ a) :
    185 ≤ ((choices 527).filter (fun p => p ≤ a)).card := by
  rw [← rankCount, ← count_spec]
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter, Finset.mem_range] at hp
  have h := hp.2
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq] at h
  apply Finset.mem_filter.mpr
  refine ⟨mem_choices.mpr ⟨⟨⟨h.1.1, by omega⟩, (small_spec h.1.1 (by omega)).mp h.1.2⟩,
    ?_⟩, by omega⟩
  exact (big_spec (q := 11111100 - p) (by omega) (by omega)).mp h.2

end RankCert

open RankCert

theorem Conjectures.Cuts.Refutefd6d9a80a81b97ff7ee4bfa2 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 18 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let I := Finset.range (k^2)
        let D := (Finset.Icc 3 (k^3)).filter Nat.Prime
        let R := fun i : ℕ => D.filter (fun p => Nat.Prime (n+2*i-p))
        let cost := fun p i : ℕ => Nat.dist i (p % (k^2)) * k^2 + i
        ∃ f : ℕ → ℕ, Set.InjOn f (I : Set ℕ) ∧
          ∀ i ∈ I, f i ∈ R i ∧
            ((R i).filter (fun p => p ≤ f i)).card ≤ 2*k*Nat.log 2 k ∧
            ∀ p ∈ R i, p < f i → ∃ j ∈ I, f j = p ∧ cost p j < cost p i) := by
  intro h
  obtain ⟨f, hinj, hf⟩ := h 23 (by decide) 11110046 (by decide) (by decide)
    ⟨5555023, by decide⟩
  have hr (i : ℕ) (hi : i < 529) := hf i (Finset.mem_range.mpr hi)
  have hl := lower f hinj (fun i hi => (hr i hi).1) (by
    intro i hi p hp hlt
    obtain ⟨j, hj, he, hc⟩ := (hr i hi).2.2 p hp hlt
    exact ⟨j, Finset.mem_range.mp hj, he, hc⟩)
  have hu : ((choices 527).filter (fun p => p ≤ f 527)).card ≤ 2*23*Nat.log 2 23 :=
    (hr 527 (by decide)).2.1
  have hlog : Nat.log 2 23 = 4 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  rw [hlog] at hu
  exact absurd ((rankLower hl).trans hu) (by decide)
