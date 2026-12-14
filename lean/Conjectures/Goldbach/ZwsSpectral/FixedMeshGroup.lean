import Conjectures.Goldbach.ZwsSpectral.FixedDivisorsGroup
import Conjectures.Goldbach.ZwsSpectral.ReflectedSumsGroup
import Conjectures.Goldbach.ZwsSpectral.UnitIntervalGroup

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- FixedMesh.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset SpectralChen.Matrix Real
open scoped Classical

def cellKey (K d : ℕ) := (Nat.log 2 d, d*K/2^(Nat.log 2 d))
def cells (S : Finset ℕ) (K : ℕ) := S.image (cellKey K)
def cell (S : Finset ℕ) (K : ℕ) (i : ℕ × ℕ) := S.filter (fun d => cellKey K d = i)
def anchor (S : Finset ℕ) (K : ℕ) (i : ℕ × ℕ) :=
  if h : (cell S K i).Nonempty then (cell S K i).min' h else 1

theorem cell_occupied {S : Finset ℕ} {K : ℕ} {i : ℕ × ℕ} (hi : i ∈ cells S K) :
    (cell S K i).Nonempty := by
  obtain ⟨d,hd,he⟩ := mem_image.mp hi
  exact ⟨d,mem_filter.mpr ⟨hd,he⟩⟩

theorem anchor_mem {S : Finset ℕ} {K : ℕ} {i : ℕ × ℕ} (hi : i ∈ cells S K) :
    anchor S K i ∈ cell S K i := by
  rw [anchor, dite_eq_left (cell_occupied hi)]
  exact min'_mem _ _

theorem anchor_le {S : Finset ℕ} {K d : ℕ} {i : ℕ × ℕ} (hd : d ∈ cell S K i) :
    anchor S K i ≤ d := by
  rw [anchor, dite_eq_left (show (cell S K i).Nonempty from ⟨d,hd⟩)]
  exact min'_le _ _ hd

theorem cell_close {K d e : ℕ} (he : 0 < e) (hk : cellKey K d = cellKey K e) :
    d*K ≤ e*(K+1) := by
  obtain ⟨hl,hq⟩ := Prod.mk.inj hk
  rw [hl] at hq
  let t := 2^Nat.log 2 e
  have ht : 0 < t := by unfold t; positivity
  have hl' : t ≤ e := Nat.pow_log_le_self _ he.ne'
  calc
    _ ≤ (d*K/t + 1)*t := (Nat.lt_mul_div_succ _ ht).le.trans_eq (by ring)
    _ = e*K/t*t+t := by unfold t; rw [hq, add_mul, one_mul]
    _ ≤ e*K+e := Nat.add_le_add (Nat.div_mul_le_self _ _) hl'
    _ = _ := by ring

theorem cells_card {N K : ℕ} (hK : 0 < K) {S : Finset ℕ} (hS : S ⊆ Icc 1 N) :
    (cells S K).card ≤ (Nat.log 2 N + 1) * (2*K) := by
  rw [← card_range (2*K), ← card_range (Nat.log 2 N+1), ← card_product]
  apply card_le_card
  intro x hx
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
  refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    (Nat.log_mono_right (b:=2) (mem_Icc.mp (hS hd)).2)), mem_range.mpr ?_⟩
  change d*K/2^(Nat.log 2 d) < 2*K
  apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
  have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  rw [pow_succ'] at he
  exact (Nat.mul_lt_mul_of_pos_right he hK).trans_eq (by ring)

theorem band_square {b : Band} (hb : b.size ≤ 1/2) {N d : ℕ}
    (hN : 2 ≤ N) (hd : d ∈ b.mods N) : d^2 ≤ N := by
  obtain ⟨⟨hp,_⟩,_,_,hlen⟩ := Band.mem.mp hd
  have hlog : 0 < log N := log_pos (by exact_mod_cast (show 1 < N from hN))
  have h : log d / log N < 1/2 := hlen.trans_le hb
  have he := (div_lt_iff₀ hlog).mp h
  have hh : log ((d:ℝ)^2) < log N := by rw [log_pow]; push_cast; linarith
  exact_mod_cast ((log_lt_log_iff (by positivity) (by positivity)).mp hh).le

def inMiddle (N x : ℕ) := N ≤ 4*x ∧ 4*x ≤ 3*N

def edges (N K : ℕ) :=
  Icc (N/4) (N/4+3*N/K+1) ∪ Icc (3*N/4) (3*N/4+3*N/K+1)

theorem edges_card (N K : ℕ) : (edges N K).card ≤ 2*(3*N/K+2) := by
  unfold edges
  refine (card_union_le _ _).trans ?_
  rw [Nat.card_Icc, Nat.card_Icc]
  omega

theorem drift {x p N K : ℕ} (hK : 4 ≤ K) (hu : 4*p ≤ 3*N)
    (hc : x*K ≤ p*(K+1)) : 4*x ≤ 4*p+3*N/K := by
  have h₁ : (4*x-4*p)*K ≤ 3*N := by
    rw [Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.mpr (by nlinarith)
  have h₂ := (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr h₁
  omega

theorem moved_inside {x p N K : ℕ} (hK : 4 ≤ K) (hN : 0 < N)
    (hu : 4*p ≤ 3*N) (hc : x*K ≤ p*(K+1)) : x < N := by
  have h := drift hK hu hc
  have ht : 3*N/K < N := (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mpr (by nlinarith)
  omega

theorem away_edges {x p N K : ℕ} (hK : 4 ≤ K) (hp : p ≤ x)
    (hc : x*K ≤ p*(K+1)) (he : x ∉ edges N K) :
    inMiddle N x ↔ inMiddle N p := by
  simp only [edges, mem_union, mem_Icc] at he
  unfold inMiddle
  by_cases hu : 4*p ≤ 3*N
  · have h := drift hK hu hc
    omega
  · omega

end SpectralChen.LargeSieve
end
end

-- FixedShift.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset SpectralChen.Matrix Real
open scoped Classical
variable {N K : ℕ}

def rows (N : ℕ) := (Ico 1 N).filter fun x => x.Coprime N
def refPoint (S : Finset ℕ) (K d : ℕ) := anchor S K (cellKey K d)
def movedRow (N K : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) (x : ℕ) :=
  ∑ d ∈ S, if d ∣ x ∧ inMiddle N (refPoint S K d * (x/d)) then a d else 0
def originalRow (N : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) (x : ℕ) :=
  ∑ d ∈ S, if d ∣ x ∧ inMiddle N x then a d else 0

theorem row_expand [NeZero N] (b : Band) (χ : DirichletCharacter ℂ N) :
    unitTransform (center N) (b.weight N) χ =
    unitTransform (rows N) (originalRow N (b.mods N) (b.cf N)) χ := by
  have he : center N = (rows N).filter (inMiddle N) := by
    ext x
    simp only [rows, inMiddle, mem_filter, mem_center, mem_Ico]
    omega
  unfold unitTransform
  rw [he, sum_filter]
  refine sum_congr rfl fun x hx => ?_
  by_cases hu : inMiddle N x
  · have hm : x ∈ center N := he.symm ▸ (mem_filter.mpr ⟨hx,hu⟩ :
      x ∈ (rows N).filter (inMiddle N))
    simp only [ite_eq_left hu, b.expand hm, originalRow, and_iff_left hu]
  · simp [originalRow, hu]

theorem moved_eq {S : Finset ℕ} (hs : S ⊆ Icc 1 N) (a : ℕ → ℝ) (hK : 4 ≤ K)
    {x : ℕ} (hx : x ∉ edges N K) : originalRow N S a x = movedRow N K S a x := by
  refine sum_congr rfl fun d hd => ?_
  by_cases hv : d ∣ x
  · have hi := mem_image_of_mem (cellKey K) hd
    have ha := mem_filter.mp (anchor_mem (show cellKey K d ∈ cells S K from hi))
    have hp : 0 < refPoint S K d := (mem_Icc.mp (hs ha.1)).1
    have hc := cell_close hp (K:=K) (d:=d) ha.2.symm
    have hl : refPoint S K d ≤ d := anchor_le (mem_filter.mpr ⟨hd,rfl⟩)
    have he : refPoint S K d * (x/d) ≤ x :=
      (Nat.mul_le_mul_right _ hl).trans_eq (Nat.mul_div_cancel' hv)
    have hh : x*K ≤ refPoint S K d*(x/d)*(K+1) := by
      simpa only [mul_right_comm d K, Nat.mul_div_cancel' hv,
        mul_right_comm (refPoint S K d) (K+1)] using Nat.mul_le_mul_right (x/d) hc
    simp only [away_edges hK he hh hx]
  · simp [hv]

theorem move_pointwise {S : Finset ℕ} {a : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ d ∈ S, |a d| ≤ A) {x : ℕ} (hx : 0 < x) :
    |originalRow N S a x - movedRow N K S a x| ≤ tau x * A := by
  rw [originalRow, movedRow, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ S, if d ∣ x then A else 0 := by
      refine sum_le_sum fun d hd => ?_
      have hb := ha d hd
      by_cases hv : d ∣ x
      · simp only [hv, true_and, ↓reduceIte]
        split_ifs <;> simp [hA, hb]
      · simp [hv]
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
        (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hx.ne'⟩))) hA

theorem moved_error [NeZero N] (b : Band) {A B : ℝ} (hA : 0 ≤ A)
    (ha : ∀ d ∈ b.mods N, |b.cf N d| ≤ A) (ht : ∀ x : ℕ, 1 ≤ x → x ≤ N → tau x ≤ B)
    (hK : 4 ≤ K) (δ : ℝ) :
    (∑ χ ∈ middleChars N δ, ‖unitTransform (center N) (b.weight N) χ -
        unitTransform (rows N) (movedRow N K (b.mods N) (b.cf N)) χ‖^2) ≤
    (N:ℝ) * ((edges N K).card * (B*A)^2) := by
  let f (x : ℕ) := originalRow N (b.mods N) (b.cf N) x -
    movedRow N K (b.mods N) (b.cf N) x
  have he (χ : DirichletCharacter ℂ N) :
      unitTransform (center N) (b.weight N) χ -
        unitTransform (rows N) (movedRow N K (b.mods N) (b.cf N)) χ =
      unitTransform (rows N) f χ := by
    rw [row_expand]
    simp only [unitTransform, f, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
  simp_rw [he]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [unit_parseval (rows N) (fun x hx => mem_range.mpr (mem_Ico.mp (mem_filter.mp hx).1).2)]
  apply mul_le_mul (by exact_mod_cast Nat.totient_le N) _ (by positivity) (by positivity)
  calc
    _ ≤ ∑ x ∈ rows N with x.Coprime N, if x ∈ edges N K then (B*A)^2 else 0 := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp (mem_filter.mp hx).1).1
      by_cases hv : x ∈ edges N K
      · rw [ite_eq_left hv, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((move_pointwise hA ha h₁).trans
          (mul_le_mul_of_nonneg_right (ht x h₁ h₂.le) hA)) _
      · simp [f, moved_eq (S:=b.mods N) (filter_subset _ _) (b.cf N) hK hv, hv]
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
        (fun _ h => (mem_filter.mp h).2))) (sq_nonneg _)

end SpectralChen.LargeSieve
end
end

-- FixedWindow.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset SpectralChen.Matrix Real DirichletCharacter
open scoped ComplexConjugate Classical
variable {N K d e r : ℕ}

def lo (N e : ℕ) := (N-1)/(4*e)
def hi (N e : ℕ) := (3*N)/(4*e)

theorem window_iff (hN : 0 < N) (he : 0 < e) (u : ℕ) :
    u ∈ Ioc (lo N e) (hi N e) ↔ inMiddle N (e*u) := by
  rw [mem_Ioc, lo, hi, Nat.div_lt_iff_lt_mul (by positivity),
    Nat.le_div_iff_mul_le (by positivity), inMiddle, show u*(4*e) = 4*(e*u) by ring]
  omega

theorem window_sum [NeZero N] (χ : DirichletCharacter ℂ N)
    (hd : 0 < d) (hdN : d.Coprime N) (he : 0 < e) (hc : d*K ≤ e*(K+1))
    (hk : 4 ≤ K) :
    (∑ x ∈ rows N with d ∣ x ∧ inMiddle N (e*(x/d)), χ x) =
      χ d * ∑ u ∈ Ioc (lo N e) (hi N e) with u.Coprime N, χ u := by
  have hN := NeZero.pos N
  rw [mul_sum]
  symm
  apply sum_bij (fun u _ => d*u)
  · intro u hu
    obtain ⟨hw,huN⟩ := mem_filter.mp hu
    have hpos : 0 < u := (Nat.zero_le _).trans_lt (mem_Ioc.mp hw).1
    have hp := (window_iff hN he u).mp hw
    have hh : d*u*K ≤ e*u*(K+1) := by
      rw [mul_right_comm d u, mul_right_comm e u]
      exact Nat.mul_le_mul_right _ hc
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr
      ⟨Nat.mul_pos hd hpos,moved_inside hk hN hp.2 hh⟩,hdN.mul_left huN⟩,
      dvd_mul_right _ _, by rw [Nat.mul_div_cancel_left _ hd]; exact hp⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  · intro x hx
    obtain ⟨hx,hv,hw⟩ := mem_filter.mp hx
    have hu : (x/d).Coprime N := (mem_filter.mp hx).2.of_dvd_left (Nat.div_dvd_of_dvd hv)
    exact ⟨x/d, mem_filter.mpr ⟨(window_iff hN he _).mpr hw, hu⟩, Nat.mul_div_cancel' hv⟩
  · intro u _
    rw [Nat.cast_mul, map_mul]

def component (b : Band) (N K : ℕ) (i : ℕ × ℕ) {r : ℕ} (χ : DirichletCharacter ℂ r) :=
  separatedTerm (cell (b.mods N) K i) (fun d => (b.cf N d:ℂ)) N
    (lo N (anchor (b.mods N) K i)) (hi N (anchor (b.mods N) K i)) χ

theorem moved_transform [NeZero N] (b : Band) (hk : 4 ≤ K) (χ : DirichletCharacter ℂ N) :
    conj (unitTransform (rows N) (movedRow N K (b.mods N) (b.cf N)) χ) =
      ∑ i ∈ cells (b.mods N) K, component b N K i χ := by
  let S := b.mods N
  let F (d : ℕ) := (b.cf N d : ℂ) *
    ∑ x ∈ rows N with d ∣ x ∧ inMiddle N (refPoint S K d*(x/d)), χ x
  calc
    _ = ∑ d ∈ S, F d := by
      simp only [unitTransform, movedRow, map_sum, map_mul, Complex.conj_ofReal,
        starRingEnd_self_apply, Complex.ofReal_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      unfold F
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      split <;> simp
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to (g:=cellKey K) (t:=cells S K)
        (fun d hd => mem_image_of_mem _ hd)]
      refine sum_congr rfl fun i hi' => ?_
      let e := anchor S K i
      have he := mem_filter.mp (anchor_mem hi')
      have he' : 0 < e := (Band.mem.mp he.1).1.1
      unfold component separatedTerm twisted
      rw [sum_mul]
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨hd,hdi⟩ := mem_filter.mp hd
      obtain ⟨⟨h₁,_⟩,_,hc,_⟩ := Band.mem.mp hd
      have hclose := cell_close he' (hdi.trans he.2.symm)
      unfold F refPoint
      rw [hdi, window_sum χ h₁ hc he' hclose hk, mul_assoc]

theorem component_induced (b : Band) (i : ℕ × ℕ) (hd : r ∣ N) (χ : DirichletCharacter ℂ r) :
    component b N K i (changeLevel hd χ) = component b N K i χ := by
  have h (d : ℕ) (hc : d.Coprime N) : changeLevel hd χ d = χ d := by
    have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc
    have he := changeLevel_eq_cast_of_dvd χ hd hu.unit
    rwa [IsUnit.unit_spec, ZMod.cast_natCast hd] at he
  unfold component separatedTerm twisted
  congr 1
  · refine sum_congr rfl fun d hd' => ?_
    rw [h d (Band.mem.mp (mem_filter.mp hd').1).2.2.1]
  · exact sum_congr rfl fun d hd' => h d (mem_filter.mp hd').2

end SpectralChen.LargeSieve
end
end

-- FixedCells.lean
section
noncomputable section
namespace SpectralChen.LargeSieve
open Finset SpectralChen.Matrix Real DirichletCharacter Filter
open scoped ComplexConjugate Classical
variable {N K : ℕ}

theorem cell_sizes {b : Band} (hb : b.size ≤ 1/2) (hN : 2 ≤ N) (hk : 4 ≤ K)
    {i : ℕ × ℕ} (hi' : i ∈ cells (b.mods N) K) :
    ∃ D X : ℕ, 1 ≤ D ∧ D^2 ≤ N ∧ 0 < X ∧ D*X ≤ 2*N ∧
      lo N (anchor (b.mods N) K i) ≤ hi N (anchor (b.mods N) K i) ∧
      hi N (anchor (b.mods N) K i) ≤ X ∧ cell (b.mods N) K i ⊆ Icc 1 D := by
  let s := cell (b.mods N) K i
  let e := anchor (b.mods N) K i
  let D := s.max' (cell_occupied hi')
  have hd : D ∈ s := max'_mem _ _
  have hd' := (mem_filter.mp hd).1
  have h₁ := (Band.mem.mp hd').1
  have he := mem_filter.mp (anchor_mem hi')
  have hp : 0 < e := (Band.mem.mp he.1).1.1
  have hc := cell_close hp ((mem_filter.mp hd).2.trans he.2.symm)
  have h₂ : D ≤ 2*e := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < K)
    exact hc.trans (by nlinarith)
  have hm : D*hi N e ≤ 2*N := by
    have h₃ := Nat.mul_div_le (3*N) (4*e)
    unfold hi
    nlinarith [Nat.mul_le_mul_right (3*N/(4*e)) h₂]
  refine ⟨D,max 1 (hi N e),h₁.1,band_square hb hN hd',by omega,?_,
    Nat.div_le_div_right (by omega),le_max_right _ _,?_⟩
  · rcases max_choice 1 (hi N e) with h|h
    · rw [h, mul_one]; omega
    · rw [h]; exact hm
  · intro d hd
    exact mem_Icc.mpr ⟨(Band.mem.mp (mem_filter.mp hd).1).1.1,le_max' _ d hd⟩

theorem cf_subpower (b : Band) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d ∈ b.mods N, |b.cf N d| ≤ (N:ℝ)^ε := by
  obtain ⟨C,hC,hb⟩ := b.cf_bound
  have hl := (tendsto_rpow_atTop (show 0 < ε/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop C),
    tau_subpower (show 0 < ε/4 by positivity), eventually_ge_atTop 1] with N hN ht h₁
  intro d hd
  have hm := (Band.mem.mp hd).1
  refine (hb N d).trans ((mul_le_mul hN (pow_le_pow_left₀ (tau_nonneg d)
    (ht d hm.1 hm.2) 2) (sq_nonneg _) (hC.trans hN)).trans_eq ?_)
  change (N:ℝ)^(ε/2)*((N:ℝ)^(ε/4))^2 = _
  rw [← rpow_natCast _ 2, ← rpow_mul (by positivity), ← rpow_add (by positivity)]
  congr 1
  push_cast
  ring

theorem cell_primitive_bound (b : Band) (hb : b.size ≤ 1/2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ K : ℕ, 4 ≤ K → ∀ i ∈ cells (b.mods N) K,
      ∀ (r : ℕ) [NeZero r] (δ : ℝ), 1 < r → r ≤ N → (r:ℝ) ≤ (N:ℝ)^(1-δ) →
      (∑ χ ∈ primitiveChars r, ‖component b N K i χ‖^2) ≤
        64*(N:ℝ)^(2-δ/2+ε) := by
  filter_upwards [separated_subpower (show 0 < 2*ε by positivity),
    cf_subpower b (show 0 < 2*ε/16 by positivity), eventually_ge_atTop 2] with N h ha hN
  intro K hk i hi' r _ δ hr hrN hδ
  obtain ⟨D,X,hD,hD₂,hX,hDX,hmn,hn,hs⟩ := cell_sizes hb hN hk hi'
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  refine (h δ r D X _ _ _ (fun d => (b.cf N d:ℂ)) hr hrN hδ hD hD₂ hX hDX hmn hn hs ?_).trans ?_
  · intro d hd
    simpa using ha d (mem_filter.mp hd).1
  · rw [mul_pow, ← rpow_natCast ((N:ℝ)^(2-δ/2+ε)) 2, ← rpow_mul (by positivity),
      show (2-δ/2+ε)*(↑(2:ℕ):ℝ) = 4-δ+2*ε by push_cast; ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem cell_middle_bound (b : Band) (hb : b.size ≤ 1/2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ K : ℕ, 4 ≤ K → ∀ i ∈ cells (b.mods N) K,
      ∀ δ : ℝ, (∑ χ ∈ middleChars N δ, ‖component b N K i χ‖^2) ≤
        tau N * (64*(N:ℝ)^(2-δ/2+ε)) := by
  filter_upwards [cell_primitive_bound b hb he] with N h
  intro _ K hk i hi' δ
  rw [middleChars, sum_filter, conductor_sum]
  calc
    _ ≤ ∑ _ ∈ N.divisors.attach, 64*(N:ℝ)^(2-δ/2+ε) := by
      refine sum_le_sum fun r _ => ?_
      have hd := Nat.dvd_of_mem_divisors r.property
      let _ : NeZero r.val := ⟨(Nat.pos_of_mem_divisors r.property).ne'⟩
      by_cases hq : 1 < r.val ∧ (r.val:ℝ) ≤ (N:ℝ)^(1-δ)
      · refine le_trans ?_ (h K hk i hi' r.val δ hq.1
          (Nat.le_of_dvd (NeZero.pos _) hd) hq.2)
        refine sum_le_sum fun χ hχ => ?_
        rw [induced_conductor χ (mem_filter.mp hχ).2 hd, ite_eq_left hq, component_induced]
      · refine le_trans (b:=0) (le_of_eq ?_) (by positivity)
        refine sum_eq_zero fun χ hχ => ?_
        rw [induced_conductor χ (mem_filter.mp hχ).2 hd, ite_eq_right hq]
    _ = _ := by rw [sum_const, card_attach, nsmul_eq_mul]; rfl

theorem moved_middle_bound (b : Band) (hb : b.size ≤ 1/2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ K : ℕ, 4 ≤ K → ∀ δ : ℝ,
      (∑ χ ∈ middleChars N δ,
        ‖unitTransform (rows N) (movedRow N K (b.mods N) (b.cf N)) χ‖^2) ≤
        ((cells (b.mods N) K).card:ℝ)^2 * (tau N * (64*(N:ℝ)^(2-δ/2+ε))) := by
  filter_upwards [cell_middle_bound b hb he] with N h
  intro _ K hk δ
  let s := cells (b.mods N) K
  calc
    _ ≤ ∑ χ ∈ middleChars N δ, (s.card:ℝ) * ∑ i ∈ s, ‖component b N K i χ‖^2 := by
      refine sum_le_sum fun χ _ => ?_
      rw [← RCLike.norm_conj, moved_transform b hk]
      exact finite_cauchy s _
    _ ≤ _ := by
      rw [← mul_sum, sum_comm, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum fun i hi => h K hk i hi δ).trans_eq (by rw [sum_const, nsmul_eq_mul]))
        (by positivity)

end SpectralChen.LargeSieve
end
end

-- SingleModulus.lean
section
noncomputable section
namespace SpectralChen.Matrix
open Filter Real Wave LargeSieve
open scoped Topology

theorem volume_pos {N : ℕ} (hN : 1 < N) : 0 < volume N := by
  have hl := Real.log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  unfold volume
  positivity

lemma even_mono : evenInfinity ≤ (atTop : Filter ℕ) := inf_le_left

theorem band_length {b : Band} {N d : ℕ} (hN : 1 < N) (h : d ∈ b.mods N) :
    (d:ℝ) < (N:ℝ)^b.size := by
  obtain ⟨⟨hd,_⟩,_,_,ht⟩ := Band.mem.mp h
  have hm : 1 < (N:ℝ) := by exact_mod_cast hN
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [Wave.len, div_lt_iff₀ (Real.log_pos hm), mul_comm] at ht
  rw [Real.rpow_def_of_pos (by linarith),← Real.exp_log hp]
  exact Real.exp_lt_exp.mpr ht

theorem band_card (b : Band) {N : ℕ} (hN : 1 < N) :
    ((b.mods N).card : ℝ) ≤ (N:ℝ)^b.size := by
  by_cases h : (b.mods N).Nonempty
  · let d := (b.mods N).max' h
    have hs : b.mods N ⊆ Finset.Icc 1 d :=
      fun _ ht => Finset.mem_Icc.mpr ⟨(Band.mem.mp ht).1.1,Finset.le_max' _ _ ht⟩
    have hh : (b.mods N).card ≤ d := by simpa using Finset.card_le_card hs
    exact le_trans (by exact_mod_cast hh : ((b.mods N).card:ℝ) ≤ d)
      (band_length hN (Finset.max'_mem _ _)).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty,Nat.cast_zero]
    positivity

theorem single_sum (b : Band) (N : ℕ) :
    (∑ m ∈ center N, b.weight N m) =
      ∑ d ∈ b.mods N, b.cf N d * count (center N) d := by
  rw [Finset.sum_congr rfl fun m (hm : m ∈ center N) => b.expand hm,Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [count_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by split <;> simp

def oneKernel (b : Band) (N : ℕ) : ℝ :=
  (∑ d ∈ b.mods N, b.cf N d * ((N.totient:ℝ)/(2*d))) / volume N

theorem one_error {N : ℕ} (b : Band) (hN : 1 < N) {B : ℝ}
    (hb : ∀ d ∈ b.mods N, |b.cf N d| ≤ B) :
    |mass b.weight N - oneKernel b N| ≤
      ((b.mods N).card : ℝ) * (B * (2 * tau N)) / volume N := by
  rw [mass,oneKernel,single_sum,← sub_div,abs_div,abs_of_pos (volume_pos hN),
    ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (volume_pos hN).le
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _d ∈ b.mods N, B * (2*tau N) := by
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨⟨hd',_⟩,_,hc,_⟩ := Band.mem.mp hd
      rw [← mul_sub,abs_mul]
      exact mul_le_mul (hb d hd) (unit_error (by omega) hd' hc)
        (abs_nonneg _) ((abs_nonneg _).trans (hb d hd))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

lemma scale_one {x : ℝ} (hp : 0 < x) :
    x^(4/5:ℝ) * (x^(1/40:ℝ) * (2*x^(1/40:ℝ))) / (x / (2*log x)) =
      4 * log x * x^(-(3/20:ℝ)) := by
  have h : x^(4/5:ℝ) * x^(1/40:ℝ) * x^(1/40:ℝ) / x = x^(-(3/20:ℝ)) := by
    rw [← rpow_add hp,← rpow_add hp, show -(3/20:ℝ) = 4/5+1/40+1/40-1 by norm_num,
      rpow_sub hp, rpow_one]
  rw [← h]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem one_saving (b : Band) (hb : b.size ≤ 4/5) :
    ∀ᶠ N : ℕ in atTop, |mass b.weight N - oneKernel b N| ≤ (N:ℝ)^(-(1/8:ℝ)) := by
  filter_upwards [eventually_ge_atTop 2,cf_subpower b (show 0 < (1/40:ℝ) by norm_num),
    tau_subpower (show 0 < (1/40:ℝ) by norm_num),
    log_loss_eventually 1 (C:=4) (by norm_num) (show 0 < (1/40:ℝ) by norm_num)] with
      N hN hc ht hl
  have hnp : 1 < (N:ℝ) := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  have hm := (band_card b hN).trans (rpow_le_rpow_of_exponent_le hnp.le hb)
  have ht' := ht N (by omega) le_rfl
  rw [pow_one] at hl
  calc
    _ ≤ _ := one_error b hN hc
    _ ≤ (N:ℝ)^(4/5:ℝ) * ((N:ℝ)^(1/40:ℝ) * (2*(N:ℝ)^(1/40:ℝ))) / volume N := by
      have hv := volume_pos hN
      have htn := tau_nonneg N
      gcongr
    _ = 4 * log N * (N:ℝ)^(-(3/20:ℝ)) := scale_one hp
    _ ≤ (N:ℝ)^(1/40:ℝ) * (N:ℝ)^(-(3/20:ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [← rpow_add hp]; norm_num

theorem mass_of_kernel {b : Band} (hb : b.size ≤ 4/5) {x : ℝ}
    (hk : Tendsto (oneKernel b) evenInfinity (𝓝 x)) :
    Tendsto (mass b.weight) evenInfinity (𝓝 x) := by
  have hz := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/8 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).mono_left even_mono
  have he := bounded_zero (u := fun N => mass b.weight N - oneKernel b N)
    hz ((one_saving b hb).filter_mono even_mono)
  simpa using he.add hk

end SpectralChen.Matrix
end
end
