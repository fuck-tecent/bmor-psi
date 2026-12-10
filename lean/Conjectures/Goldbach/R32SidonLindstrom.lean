import Mathlib

/- Lindström 的实数界包含平方根与四次方根。为分别向下取整，这里从 Ruzsa 的
   平移计数出发，在区间两端同时估计两种宽度的窗口。剩余的整数参数共用同一条加权计数不等式。 -/
namespace SidonLindstrom

/-- `Window A b x` 计数满足 `a ≤ x < a+b` 的 `a ∈ A`。 -/
def Window (A : Finset ℕ) (b x : ℕ) : ℕ :=
  (A.filter (fun a => a ≤ x ∧ x < a + b)).card

theorem window_weighted {A : Finset ℕ} {n b : ℕ} (hA : A ⊆ Finset.range n)
    (f : ℕ → ℕ) : (∑ x ∈ Finset.range (n+b), f x * Window A b x) =
      ∑ a ∈ A, ∑ d ∈ Finset.range b, f (a+d) := by
  classical
  let X := Finset.range (n+b)
  calc
    _ = ∑ x ∈ X, ∑ a ∈ A, if a ≤ x ∧ x < a+b then f x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter]
      simp [Window, Nat.mul_comm]
    _ = ∑ a ∈ A, ∑ x ∈ X, if a ≤ x ∧ x < a+b then f x else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      have han := Finset.mem_range.mp (hA ha)
      have hi : X.filter (fun x => a ≤ x ∧ x < a+b) = Finset.Ico a (a+b) := by
        ext x
        simp only [X, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [← Finset.sum_filter, hi, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

/-- 两个不同平移的公共点至多一个，因而二阶矩扣除对角项后至多为 `b*(b−1)`。 -/
theorem window_moments {A : Finset ℕ} {n b : ℕ} (hA : A ⊆ Finset.range n)
    (hs : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
      Multiset.ofList [a,b] = Multiset.ofList [c,d]) :
    (∑ x ∈ Finset.range (n+b), Window A b x) = A.card*b ∧
    (∑ x ∈ Finset.range (n+b), (Window A b x)^2) + b ≤ b*(A.card+b) := by
  classical
  let X := Finset.range (n+b)
  let M (x : ℕ) := A.filter (fun a => a ≤ x ∧ x < a + b)
  have htotal : (∑ x ∈ X, Window A b x) = A.card*b := by
    simpa [X] using window_weighted (b := b) hA (fun _ => 1)
  refine ⟨htotal, ?_⟩
  let shifts : (Σ _x : ℕ, ℕ × ℕ) → ℕ × ℕ :=
    fun p => (p.1 - p.2.1, p.1 - p.2.2)
  have hcount : (X.sigma (fun x => (M x).offDiag)).card ≤ (Finset.range b).offDiag.card := by
    apply Finset.card_le_card_of_injOn shifts
    · rintro ⟨x,a,c⟩ hx
      obtain ⟨ha, hc, hac⟩ := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hx).2
      obtain ⟨_, hax, hxa⟩ := Finset.mem_filter.mp ha
      obtain ⟨_, hcx, hxc⟩ := Finset.mem_filter.mp hc
      change (x-a,x-c) ∈ (Finset.range b).offDiag
      simp only [Finset.mem_offDiag, Finset.mem_range]
      dsimp at hac hax hxa hcx hxc ⊢
      omega
    · rintro ⟨x,a,c⟩ hx ⟨y,d,e⟩ hy h
      obtain ⟨ha, hc, hac⟩ := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hx).2
      obtain ⟨hd, he, _⟩ := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hy).2
      obtain ⟨haA, hax, _⟩ := Finset.mem_filter.mp ha
      obtain ⟨hcA, hcx, _⟩ := Finset.mem_filter.mp hc
      obtain ⟨hdA, hdy, _⟩ := Finset.mem_filter.mp hd
      obtain ⟨heA, hey, _⟩ := Finset.mem_filter.mp he
      change (x-a,x-c) = (y-d,y-e) at h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      dsimp at hac hax hcx hdy hey haA hcA hdA heA
      have hm := hs a haA e heA d hdA c hcA (by omega)
      have ham : a ∈ Multiset.ofList [d,c] := hm ▸ (by simp : a ∈ Multiset.ofList [a,e])
      have had : a = d ∨ a = c := by simpa using ham
      have h₃ := had.resolve_right hac
      have h₄ : x = y := by omega
      have h₅ : c = e := by omega
      subst_vars
      rfl
  rw [Finset.card_sigma, Finset.offDiag_card, Finset.card_range] at hcount
  have hdecomp : (∑ x ∈ X, (Window A b x)^2) =
      (∑ x ∈ X, (M x).offDiag.card) + A.card*b := by
    rw [← htotal, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.offDiag_card]
    change (M x).card ^ 2 = (M x).card * (M x).card - (M x).card + (M x).card
    rw [Nat.sub_add_cancel (Nat.le_mul_self _), pow_two]
  change (∑ x ∈ X, (Window A b x)^2) + b ≤ _
  rw [hdecomp, Nat.mul_add, Nat.mul_comm b A.card]
  have hb := Nat.sub_add_cancel (Nat.le_mul_self b)
  omega

def Variance (A : Finset ℕ) (n b i : ℕ) : ℤ :=
  ∑ x ∈ Finset.range (n+b), ((Window A b x : ℤ) - i)^2

private theorem window_twice (A : Finset ℕ) (b y : ℕ) :
    Window A (2*b) (b+y) = Window A b y + Window A b (b+y) := by
  let T := A.filter (fun a => a ≤ b+y ∧ b+y < a + 2*b)
  have hleft : T.filter (fun a => a ≤ y) = A.filter (fun a => a ≤ y ∧ y < a+b) := by
    ext a
    by_cases ha : a ∈ A <;> simp [T, ha]
    omega
  have hright : T.filter (fun a => ¬ a ≤ y) = A.filter (fun a => a ≤ b+y ∧ b+y < a+b) := by
    ext a
    by_cases ha : a ∈ A <;> simp [T, ha]
    omega
  have h := Finset.card_filter_add_card_filter_not (s := T) (fun a => a ≤ y)
  rw [hleft, hright] at h
  exact h.symm

private theorem window_begin (A : Finset ℕ) {b y : ℕ} (hy : y < b) :
    Window A (2*b) y = Window A b y := by
  apply congrArg Finset.card
  ext a
  by_cases ha : a ∈ A <;> simp [ha]
  omega

private theorem window_end {A : Finset ℕ} {n b x : ℕ} (hA : A ⊆ Finset.Ico 1 n)
    (hx : n + b ≤ x) : Window A b x = 0 := by
  simp only [Window, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a ha h
  have := (Finset.mem_Ico.mp (hA ha)).2
  omega

private theorem four_blocks (f : ℕ → ℤ) (hf : ∀ x, 0 ≤ f x) {b s : ℕ} (hs : 2*b ≤ s) :
    (∑ y ∈ Finset.range b, ((f y + f (b+y)) + (f (s+y) + f (s+b+y)))) ≤
      ∑ x ∈ Finset.range (s+2*b), f x := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := f)
    (Finset.range_mono hs) (fun x _ _ => hf x)
  rw [Finset.sum_range_add f s (2*b)]
  rw [two_mul, Finset.sum_range_add] at h
  simp only [two_mul, Finset.sum_range_add, Finset.sum_add_distrib]
  simp only [← Nat.add_assoc] at *
  linarith

/-- 两种窗口在同一端点附近的四个计数分别为 `a, c, a, a+c`。 -/
private theorem four_squares (a c i : ℤ) :
    3*i^2 ≤ 5*((a-i)^2 + (c-i)^2 + ((a-2*i)^2 + (a+c-2*i)^2)) := by
  nlinarith only [sq_nonneg (2*c+a-3*i), sq_nonneg (5*a-7*i)]

theorem window_boundary {A : Finset ℕ} {n b i : ℕ} (hA : A ⊆ Finset.Ico 1 n)
    (hsep : 4*b ≤ n) :
    6*(b:ℤ)*(i:ℤ)^2 ≤ 5*(Variance A n b i + Variance A n (2*b) (2*i)) := by
  let f (x : ℕ) : ℤ := ((Window A b x : ℤ) - i)^2
  let g (x : ℕ) : ℤ := ((Window A (2*b) x : ℤ) - 2*i)^2
  let L (y : ℕ) := (f y + f (b+y)) + (f (n-b+y) + f (n+y))
  let R (y : ℕ) := (g y + g (b+y)) + (g (n+y) + g (n+b+y))
  have hb : n-b+b = n := by omega
  have hF := four_blocks f (fun _ => sq_nonneg _) (b := b) (s := n-b) (by omega)
  have hG := four_blocks g (fun _ => sq_nonneg _) (b := b) (s := n) (by omega)
  rw [hb, show n-b+2*b = n+b by omega] at hF
  have hloc (y : ℕ) (hy : y < b) : 6*(i:ℤ)^2 ≤ 5*(L y + R y) := by
    have hstart := four_squares (Window A b y) (Window A b (b+y)) i
    have hfinish := four_squares (Window A b (n+y)) (Window A b (n-b+y)) i
    have hleft := window_twice A b y
    have hright := window_twice A b (n-b+y)
    rw [show b+(n-b+y) = n+y by omega] at hright
    have hfar := window_twice A b (n+y)
    rw [show b+(n+y) = n+b+y by omega, window_end hA (by omega : n+b ≤ n+b+y), add_zero] at hfar
    dsimp [L, R, f, g]
    rw [window_begin A hy, hleft, hright, hfar]
    push_cast
    nlinarith only [hstart, hfinish]
  have hsum := Finset.sum_le_sum (s := Finset.range b)
    (fun y hy => hloc y (Finset.mem_range.mp hy))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  change (∑ y ∈ Finset.range b, L y) ≤ Variance A n b i at hF
  have hG' : (∑ y ∈ Finset.range b, R y) ≤ Variance A n (2*b) (2*i) := by
    simpa only [R, g, Variance, Nat.cast_mul, Nat.cast_ofNat] using hG
  nlinarith only [hsum, hF, hG']

private theorem variance_ceiling {A : Finset ℕ} {n b : ℕ} (hA : A ⊆ Finset.range n)
    (hs : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
      Multiset.ofList [a,b] = Multiset.ofList [c,d]) (i : ℕ) :
    Variance A n b i ≤ (b:ℤ) * ((A.card:ℤ) + b) - b -
      2*i*((A.card:ℤ)*b) + ((n:ℤ)+b)*i^2 := by
  obtain ⟨ht, he⟩ := window_moments (b := b) hA hs
  have ht' : (∑ x ∈ Finset.range (n+b), (Window A b x : ℤ)) = (A.card:ℤ)*b := by
    exact_mod_cast ht
  have he' : (∑ x ∈ Finset.range (n+b), (Window A b x : ℤ)^2) + b ≤
      (b:ℤ) * ((A.card:ℤ)+b) := by exact_mod_cast he
  have hx (x : ℕ) : ((Window A b x : ℤ) - i)^2 =
      (Window A b x : ℤ)^2 - 2*i*Window A b x + (i:ℤ)^2 := by ring
  unfold Variance
  simp only [hx, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, ht']
  linarith

/-- 在长度 `Q²` 的区间内比较宽度 `iQ` 与 `2iQ`，得到只含整数参数的必要条件。 -/
theorem window_numeric {A : Finset ℕ} {Q u i : ℕ} (hA : A ⊆ Finset.Ico 1 (Q*Q))
    (hs : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
      Multiset.ofList [a,b] = Multiset.ofList [c,d])
    (hm : A.card = Q+u) (hi : 0 < i) (hsep : 4*i ≤ Q) :
    50*i*u ≤ 39*i*i + 15*(Q+u-1) := by
  have hA' : A ⊆ Finset.range (Q*Q) :=
    fun _ ha => Finset.mem_range.mpr (Finset.mem_Ico.mp (hA ha)).2
  have h₀ := window_boundary (b := i*Q) (i := i) hA (by
    simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_right Q hsep)
  have h₁ := variance_ceiling (b := i*Q) hA' hs i
  have h₂ := variance_ceiling (b := 2*(i*Q)) hA' hs (2*i)
  rw [hm] at h₁ h₂
  push_cast at h₀ h₁ h₂
  have hQ : 0 < Q := by omega
  have hp : 0 < (i:ℤ)*Q := by positivity
  zify [show 1 ≤ Q+u by omega]
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [h₀, h₁, h₂]


private theorem grid_blocks (J H : ℕ) (f : ℕ → ℕ) :
    ∑ d ∈ Finset.range (J * H), f d =
      ∑ j ∈ Finset.range J, ∑ r ∈ Finset.range H, f (j * H + r) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem grid_shift (f : ℕ → ℕ) (J H a : ℕ) (hH : 0 < H) :
    ∑ d ∈ Finset.range (J * H), f ((a + d) / H) =
      ∑ r ∈ Finset.range H, ∑ j ∈ Finset.range J, f ((a + r) / H + j) := by
  rw [grid_blocks, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show a + (j * H + r) = a + r + j * H by omega, Nat.add_mul_div_right _ _ hH]

/-- 将每个平移量写成 `kH+r`，逐个余数使用网格上的覆盖不等式。 -/
theorem grid_cover {ι : Type*} (s : Finset ι) (ell : ι → ℕ) (w : ι → ℕ → ℕ)
    {H J C a : ℕ} (hH : 0 < H) (ha : a + (H - 1) < J * H)
    (hcov : ∀ j < J, C ≤ ∑ t ∈ s, ∑ k ∈ Finset.range (ell t), w t (j + k)) :
    H * C ≤ ∑ t ∈ s, ∑ d ∈ Finset.range (ell t * H), w t ((a + d) / H) := by
  calc
    H * C = ∑ r ∈ Finset.range H, C := by simp
    _ ≤ ∑ r ∈ Finset.range H, ∑ t ∈ s, ∑ k ∈ Finset.range (ell t),
          w t ((a + r) / H + k) := by
      refine Finset.sum_le_sum fun r hr => hcov _ ((Nat.div_lt_iff_lt_mul hH).mpr ?_)
      have := Finset.mem_range.mp hr
      omega
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => (grid_shift (w t) (ell t) H a hH).symm

theorem grid_sum (f : ℕ → ℕ) (J H : ℕ) (hH : 0 < H) :
    ∑ d ∈ Finset.range (J * H), f (d / H) = H * ∑ j ∈ Finset.range J, f j := by
  rw [grid_blocks, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    ∑ r ∈ Finset.range H, f ((j * H + r) / H) = ∑ r ∈ Finset.range H, f j := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hH,
        Nat.div_eq_of_lt (Finset.mem_range.mp hr), Nat.zero_add]
    _ = _ := by simp


/-- 一行给出窗口的格数、重复次数和各格上的非负整数权重。 -/
structure GridRow where
  width : ℕ
  copies : ℕ
  levels : List ℕ

structure GridTable where
  step : ℕ
  cells : ℕ
  cover : ℕ
  rows : List GridRow

def GridRow.level (r : GridRow) (j : ℕ) : ℕ := r.levels[j]?.getD 0

def GridRow.weight (r : GridRow) (j : ℕ) : ℕ := r.copies * r.level j

def GridRow.cost (r : GridRow) (H J : ℕ) : ℕ :=
  r.copies * (r.width * (r.width * H - 1) +
    ∑ j ∈ Finset.range (J + r.width), r.level j * (r.level j + 1))

def GridTable.row (T : GridTable) (i : ℕ) : GridRow :=
  T.rows[i]?.getD ⟨0, 0, []⟩

/-- 每个起始格的覆盖权重至少为 `cover`，而所有行的总代价小于 `2*m*cover`。 -/
def ValidGrid (T : GridTable) (n m : ℕ) : Prop :=
  0 < T.step ∧ n + (T.step - 1) ≤ T.cells * T.step ∧
    (∀ j ∈ Finset.range T.cells, T.cover ≤ ∑ i ∈ Finset.range T.rows.length,
      ∑ k ∈ Finset.range (T.row i).width, (T.row i).weight (j+k)) ∧
    (∑ i ∈ Finset.range T.rows.length, (T.row i).cost T.step T.cells) < 2*m*T.cover

instance (T : GridTable) (n m : ℕ) : Decidable (ValidGrid T n m) := by
  unfold ValidGrid
  infer_instance

private theorem quadratic_bound (k r : ℕ) :
    2*(k*r) ≤ r*(r-1) + k*(k+1) := by
  cases r with
  | zero => simp
  | succ t =>
    simp only [Nat.add_one_sub_one]
    rcases le_or_gt k t with h | h
    · nlinarith [Nat.sub_add_cancel h,
        Nat.zero_le ((t-k)*(t-k+1))]
    · have h' : t+1 ≤ k := h
      have h₁ := Nat.sub_add_cancel h'
      nlinarith [Nat.zero_le ((k-(t+1))*(k-(t+1)+1))]

private theorem pairs_and_singletons (r : ℕ) : r^2 = r*(r-1) + r := by
  cases r with
  | zero => rfl
  | succ t =>
    simp
    ring

/-- 用整数不等式 `2kr ≤ r(r−1)+k(k+1)` 对窗口的有序点对数加权。 -/
private theorem row_bound {A : Finset ℕ} {J H : ℕ} (hH : 0 < H)
    (hA : A ⊆ Finset.range (J*H))
    (hs : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d →
      Multiset.ofList [a,b] = Multiset.ofList [c,d]) (r : GridRow) :
    2 * (∑ a ∈ A, ∑ d ∈ Finset.range (r.width*H), r.weight ((a+d)/H)) ≤ H*r.cost H J := by
  let b := r.width*H
  let X := Finset.range (J*H+b)
  let R := Window A b
  let K := fun x => r.level (x/H)
  obtain ⟨h1,h2⟩ := window_moments (b := b) hA hs
  change (∑ x ∈ X, R x) = A.card*b at h1
  change (∑ x ∈ X, (R x)^2) + b ≤ b*(A.card+b) at h2
  have hp : (∑ x ∈ X, R x*(R x-1)) ≤ b*(b-1) := by
    simp only [pairs_and_singletons, Finset.sum_add_distrib, h1] at h2
    have hb := pairs_and_singletons b
    nlinarith only [h2, hb]
  have hlin := Finset.sum_le_sum (s := X) (fun x _ => quadratic_bound (K x) (R x))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hlin
  have hcost : (∑ x ∈ X, K x*(K x+1)) = H * ∑ j ∈ Finset.range (J+r.width),
      r.level j * (r.level j+1) := by
    simpa only [X, b, K, Nat.add_mul] using
      grid_sum (fun j => r.level j * (r.level j+1)) (J+r.width) H hH
  have hm := window_weighted (b := b) hA K
  change (∑ x ∈ X, K x * R x) = _ at hm
  rw [hcost, hm] at hlin
  have hun : 2 * (∑ a ∈ A, ∑ d ∈ Finset.range b, K (a+d)) ≤
      H*(r.width*(b-1) + ∑ j ∈ Finset.range (J+r.width), r.level j*(r.level j+1)) := by
    calc
      _ ≤ b*(b-1) + H * ∑ j ∈ Finset.range (J+r.width), r.level j*(r.level j+1) := by omega
      _ = _ := by dsimp [b]; ring
  have h := Nat.mul_le_mul_left r.copies hun
  simpa only [GridRow.weight, GridRow.cost, b, K, ← Finset.mul_sum, Nat.mul_assoc,
    Nat.mul_left_comm, Nat.mul_comm] using h

private theorem grid_excludes {T : GridTable} {n m : ℕ} (hT : ValidGrid T n m)
    {A : Finset ℕ} (hA : A ⊆ Finset.range n)
    (hs : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d →
      Multiset.ofList [a,b] = Multiset.ofList [c,d]) (hm : A.card=m) : False := by
  obtain ⟨hH, hsize, hcov, hcost⟩ := hT
  let S := Finset.range T.rows.length
  have hA' : A ⊆ Finset.range (T.cells*T.step) := hA.trans (Finset.range_mono (by omega))
  have hpoint (a : ℕ) (ha : a ∈ A) :=
    grid_cover S (fun i => (T.row i).width) (fun i => (T.row i).weight) hH
      (show a+(T.step-1) < T.cells*T.step by have := Finset.mem_range.mp (hA ha); omega)
      (fun j hj => hcov j (Finset.mem_range.mpr hj))
  have hl := Finset.sum_le_sum (s := A) hpoint
  rw [Finset.sum_comm (s := A) (t := S)] at hl
  simp only [Finset.sum_const, nsmul_eq_mul, hm] at hl
  have hr := Finset.sum_le_sum (s := S) (fun i _ => row_bound hH hA' hs (T.row i))
  simp only [← Finset.mul_sum] at hr
  have hc := Nat.mul_lt_mul_of_pos_left hcost hH
  change T.step*(∑ i ∈ S, (T.row i).cost T.step T.cells) < _ at hc
  nlinarith only [hl, hr, hc]


def exceptionalPairs : List (ℕ × ℕ) :=
  [(2, 2), (3, 2), (4, 2), (5, 3), (6, 3), (7, 3), (8, 3), (9, 3),
   (14, 4), (15, 4), (16, 4), (23, 5), (24, 5), (25, 5), (34, 6), (35, 6), (36, 6),
   (46, 7), (47, 7), (48, 7), (49, 7), (62, 8), (63, 8), (64, 8),
   (79, 9), (80, 9), (81, 9), (98, 10), (99, 10), (100, 10),
   (120, 11), (121, 11), (143, 12), (144, 12), (169, 13)]

private def testWidth (Q u : ℕ) : ℕ := min ((25 * u + 19) / 39) (Q / 4)

set_option maxHeartbeats 2000000 in
private theorem small_parameters : ∀ v : Fin 15, ∀ d : Fin 27,
    let u := v.val
    let Q := u^2 - d.val
    let i := testWidth Q u
    (u - 1)^2 < Q → (0 < i → 50*i*u ≤ 39*i*i + 15*(Q+u-1)) →
      (Q,u) ∈ exceptionalPairs ∨ Q = 1 := by decide

theorem number_split {Q u : ℕ} (hQ : 0 < Q) (hu : 0 < u)
    (hlo : (u-1)^2 < Q) (hhi : Q ≤ u^2)
    (hnum : ∀ i : ℕ, 0 < i → 4*i ≤ Q → 50*i*u ≤ 39*i*i + 15*(Q+u-1)) :
    (Q,u) ∈ exceptionalPairs ∨ Q = 1 := by
  by_cases hs : u < 15
  · have hu' : u - 1 + 1 = u := by omega
    have hsq : u^2 = (u-1)^2 + 2*(u-1) + 1 := by
      calc
        u^2 = (u-1+1)^2 := by rw [hu']
        _ = _ := by ring
    have hd : u^2-Q < 27 := by omega
    have h := small_parameters ⟨u, hs⟩ ⟨u^2-Q, hd⟩
    dsimp only at h
    rw [show u^2 - (u^2-Q) = Q by omega] at h
    apply h hlo
    intro hi
    apply hnum _ hi
    have := min_le_right ((25*u+19)/39) (Q/4)
    unfold testWidth
    omega
  · let i := (25*u+19)/39
    have hi : 0 < i := by dsimp [i]; omega
    have hsep : 4*i ≤ Q := by
      have h := Nat.mul_le_mul_right (u-1) (show 5 ≤ u-1 by omega)
      rw [pow_two] at hlo
      dsimp [i]
      omega
    have h := hnum i hi hsep
    have hr : 39*i ≤ 25*u+19 := by dsimp [i]; omega
    have hl : 25*u ≤ 39*i+19 := by dsimp [i]; omega
    have hu' : (15 : ℤ) ≤ u := by exact_mod_cast (show 15 ≤ u by omega)
    zify [show 1 ≤ Q+u by omega] at h hhi hr hl
    have he : ((39:ℤ)*i - 25*u)^2 ≤ 361 := by
      nlinarith only [mul_nonneg (show 0 ≤ 19 - ((39:ℤ)*i - 25*u) by omega)
        (show 0 ≤ 19 + ((39:ℤ)*i - 25*u) by omega)]
    have hp := mul_le_mul_of_nonneg_right hu' (show (0:ℤ) ≤ u by positivity)
    exfalso
    nlinarith only [h, hhi, he, hp, hu']


/- 以下权重只依赖于两个根参数。每张表的覆盖量和代价均由内核逐项计算。 -/
private def grid2 : GridTable :=
  ⟨2, 3, 2, [
    ⟨2, 1, [1, 1, 1, 1]⟩]⟩

private theorem grid2_valid : ValidGrid grid2 (2 * 2) (2 + 2) := by
  decide

private def grid3 : GridTable :=
  ⟨3, 4, 3, [
    ⟨2, 1, [1, 2, 1, 2, 1]⟩]⟩

private theorem grid3_valid : ValidGrid grid3 (3 * 3) (3 + 2) := by
  decide

private def grid4 : GridTable :=
  ⟨3, 6, 12, [
    ⟨1, 1, [1, 0, 0, 0, 0, 1]⟩,
    ⟨2, 1, [1, 2, 1, 1, 1, 2, 1]⟩,
    ⟨4, 1, [1, 2, 2, 3, 2, 3, 2, 2, 1]⟩]⟩

private theorem grid4_valid : ValidGrid grid4 (4 * 4) (4 + 2) := by
  decide

private def grid5 : GridTable :=
  ⟨8, 4, 4, [
    ⟨2, 1, [2, 2, 2, 2, 2]⟩]⟩

private theorem grid5_valid : ValidGrid grid5 (5 * 5) (5 + 3) := by
  decide

private def grid6 : GridTable :=
  ⟨12, 4, 32, [
    ⟨1, 4, [2, 1, 1, 2]⟩,
    ⟨2, 4, [2, 4, 3, 4, 2]⟩]⟩

private theorem grid6_valid : ValidGrid grid6 (6 * 6) (6 + 3) := by
  decide

private def grid7 : GridTable :=
  ⟨16, 4, 2, [
    ⟨1, 1, [2, 2, 2, 2]⟩]⟩

private theorem grid7_valid : ValidGrid grid7 (7 * 7) (7 + 3) := by
  decide

private def grid8 : GridTable :=
  ⟨16, 5, 32, [
    ⟨1, 4, [2, 1, 2, 1, 2]⟩,
    ⟨2, 4, [2, 4, 3, 3, 4, 2]⟩]⟩

private theorem grid8_valid : ValidGrid grid8 (8 * 8) (8 + 3) := by
  decide

private def grid9 : GridTable :=
  ⟨10, 9, 95, [
    ⟨1, 1, [2, 0, 0, 1, 1, 1, 0, 0, 2]⟩,
    ⟨2, 3, [2, 3, 1, 2, 2, 2, 2, 1, 3, 2]⟩,
    ⟨3, 4, [2, 3, 4, 2, 3, 3, 3, 2, 4, 3, 2]⟩,
    ⟨4, 2, [2, 3, 4, 5, 4, 4, 4, 4, 5, 4, 3, 2]⟩,
    ⟨4, 1, [2, 3, 4, 5, 3, 4, 4, 3, 5, 4, 3, 2]⟩]⟩

private theorem grid9_valid : ValidGrid grid9 (9 * 9) (9 + 3) := by
  decide

private def grid14 : GridTable :=
  ⟨39, 6, 14, [
    ⟨1, 2, [3, 2, 2, 2, 2, 3]⟩,
    ⟨2, 1, [3, 5, 5, 5, 5, 5, 3]⟩]⟩

private theorem grid14_valid : ValidGrid grid14 (14 * 14) (14 + 4) := by
  decide

private def grid15 : GridTable :=
  ⟨32, 8, 34, [
    ⟨1, 1, [3, 1, 2, 2, 2, 2, 1, 3]⟩,
    ⟨2, 1, [3, 5, 3, 4, 4, 4, 3, 5, 3]⟩,
    ⟨2, 1, [3, 5, 3, 4, 3, 4, 3, 5, 3]⟩,
    ⟨3, 1, [3, 5, 7, 5, 6, 6, 5, 7, 5, 3]⟩]⟩

private theorem grid15_valid : ValidGrid grid15 (15 * 15) (15 + 4) := by
  decide

private def grid16 : GridTable :=
  ⟨8, 33, 846, [
    ⟨1, 17, [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]⟩,
    ⟨3, 2, [2, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 2]⟩,
    ⟨3, 4, [2, 3, 3, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 3, 3, 2]⟩,
    ⟨6, 4, [2, 3, 3, 4, 4, 4, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 2, 2, 2, 2, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 4, 4, 4, 3, 3, 2]⟩,
    ⟨9, 4, [2, 3, 3, 4, 4, 4, 5, 5, 5, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 5, 5, 5, 4, 4, 4, 3, 3, 2]⟩,
    ⟨9, 4, [2, 3, 3, 3, 4, 4, 5, 5, 5, 4, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 4, 5, 5, 5, 4, 4, 3, 3, 3, 2]⟩,
    ⟨11, 4, [2, 3, 3, 3, 4, 4, 5, 5, 5, 6, 7, 5, 5, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 5, 5, 7, 6, 5, 5, 5, 4, 4, 3, 3, 3, 2]⟩,
    ⟨12, 4, [2, 3, 3, 4, 4, 4, 5, 5, 5, 6, 7, 7, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 7, 7, 6, 5, 5, 5, 4, 4, 4, 3, 3, 2]⟩]⟩

private theorem grid16_valid : ValidGrid grid16 (16 * 16) (16 + 4) := by
  decide

private def grid23 : GridTable :=
  ⟨88, 7, 23, [
    ⟨1, 3, [4, 3, 3, 3, 3, 3, 4]⟩,
    ⟨2, 1, [4, 7, 7, 7, 7, 7, 7, 4]⟩]⟩

private theorem grid23_valid : ValidGrid grid23 (23 * 23) (23 + 5) := by
  decide

private def grid24 : GridTable :=
  ⟨64, 10, 90, [
    ⟨1, 3, [4, 2, 2, 2, 2, 2, 2, 2, 2, 4]⟩,
    ⟨2, 4, [4, 6, 4, 5, 5, 5, 5, 5, 4, 6, 4]⟩,
    ⟨3, 2, [4, 6, 9, 7, 8, 7, 7, 8, 7, 9, 6, 4]⟩]⟩

private theorem grid24_valid : ValidGrid grid24 (24 * 24) (24 + 5) := by
  decide

private def grid25 : GridTable :=
  ⟨26, 25, 328, [
    ⟨1, 2, [3, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 3]⟩,
    ⟨1, 2, [3, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 3]⟩,
    ⟨2, 1, [3, 4, 1, 1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1, 1, 1, 1, 4, 3]⟩,
    ⟨3, 2, [3, 4, 5, 2, 2, 2, 3, 3, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3, 3, 3, 2, 2, 2, 5, 4, 3]⟩,
    ⟨4, 1, [3, 4, 5, 6, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 6, 5, 4, 3]⟩,
    ⟨5, 3, [3, 4, 5, 6, 7, 4, 4, 5, 5, 5, 5, 5, 5, 5, 4, 5, 5, 5, 5, 5, 5, 5, 4, 4, 7, 6, 5, 4, 3]⟩,
    ⟨6, 2, [3, 4, 5, 6, 7, 8, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 5, 8, 7, 6, 5, 4, 3]⟩,
    ⟨7, 3, [3, 4, 5, 6, 7, 8, 9, 6, 6, 7, 7, 7, 7, 7, 7, 6, 7, 7, 7, 7, 7, 7, 6, 6, 9, 8, 7, 6, 5, 4, 3]⟩]⟩

private theorem grid25_valid : ValidGrid grid25 (25 * 25) (25 + 5) := by
  decide

private def grid34 : GridTable :=
  ⟨116, 11, 261, [
    ⟨1, 7, [5, 2, 3, 3, 3, 3, 3, 3, 3, 2, 5]⟩,
    ⟨2, 2, [5, 7, 6, 7, 6, 6, 6, 6, 7, 6, 7, 5]⟩,
    ⟨2, 11, [5, 7, 6, 6, 6, 6, 6, 6, 6, 6, 7, 5]⟩,
    ⟨2, 2, [5, 7, 5, 6, 6, 6, 6, 6, 6, 5, 7, 5]⟩,
    ⟨3, 2, [5, 7, 11, 9, 10, 10, 10, 10, 10, 9, 11, 7, 5]⟩]⟩

private theorem grid34_valid : ValidGrid grid34 (34 * 34) (34 + 6) := by
  decide

private def grid35 : GridTable :=
  ⟨102, 13, 239, [
    ⟨1, 5, [5, 2, 2, 3, 2, 2, 2, 2, 2, 3, 2, 2, 5]⟩,
    ⟨2, 4, [5, 7, 4, 5, 5, 5, 5, 5, 5, 5, 5, 4, 7, 5]⟩,
    ⟨3, 2, [5, 7, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 7, 5]⟩,
    ⟨3, 5, [5, 7, 9, 7, 8, 8, 8, 8, 8, 8, 8, 7, 9, 7, 5]⟩,
    ⟨3, 1, [4, 6, 9, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 6, 4]⟩]⟩

private theorem grid35_valid : ValidGrid grid35 (35 * 35) (35 + 6) := by
  decide

private def grid36 : GridTable :=
  ⟨59, 23, 1228, [
    ⟨1, 8, [4, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 4]⟩,
    ⟨2, 13, [4, 5, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 5, 4]⟩,
    ⟨2, 5, [4, 5, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 5, 4]⟩,
    ⟨3, 3, [4, 5, 7, 3, 4, 5, 5, 5, 4, 4, 5, 4, 4, 4, 5, 4, 4, 5, 5, 5, 4, 3, 7, 5, 4]⟩,
    ⟨3, 3, [4, 5, 7, 3, 4, 4, 5, 5, 4, 4, 5, 4, 4, 4, 5, 4, 4, 5, 5, 4, 4, 3, 7, 5, 4]⟩,
    ⟨4, 15, [4, 5, 7, 8, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 8, 7, 5, 4]⟩,
    ⟨5, 11, [4, 5, 7, 8, 10, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 10, 8, 7, 5, 4]⟩,
    ⟨5, 6, [4, 5, 7, 8, 10, 7, 7, 8, 8, 8, 7, 8, 8, 8, 8, 8, 7, 8, 8, 8, 7, 7, 10, 8, 7, 5, 4]⟩]⟩

private theorem grid36_valid : ValidGrid grid36 (36 * 36) (36 + 6) := by
  decide

private def grid46 : GridTable :=
  ⟨212, 11, 22, [
    ⟨1, 1, [6, 3, 4, 4, 4, 4, 4, 4, 4, 3, 6]⟩,
    ⟨2, 1, [6, 10, 9, 9, 9, 9, 9, 9, 9, 9, 10, 6]⟩]⟩

private theorem grid46_valid : ValidGrid grid46 (46 * 46) (46 + 7) := by
  decide

private def grid47 : GridTable :=
  ⟨221, 11, 22, [
    ⟨1, 1, [6, 3, 4, 4, 4, 4, 4, 4, 4, 3, 6]⟩,
    ⟨2, 1, [6, 10, 9, 9, 9, 9, 9, 9, 9, 9, 10, 6]⟩]⟩

private theorem grid47_valid : ValidGrid grid47 (47 * 47) (47 + 7) := by
  decide

private def grid48 : GridTable :=
  ⟨154, 16, 222, [
    ⟨1, 8, [5, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 5]⟩,
    ⟨2, 3, [5, 8, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 8, 5]⟩,
    ⟨3, 5, [5, 8, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 8, 5]⟩,
    ⟨3, 1, [5, 8, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 8, 5]⟩]⟩

private theorem grid48_valid : ValidGrid grid48 (48 * 48) (48 + 7) := by
  decide

private def grid49 : GridTable :=
  ⟨160, 16, 2150, [
    ⟨1, 58, [5, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 5]⟩,
    ⟨2, 62, [5, 8, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 8, 5]⟩,
    ⟨3, 5, [5, 8, 11, 9, 10, 9, 9, 9, 9, 9, 9, 9, 9, 10, 9, 11, 8, 5]⟩,
    ⟨3, 26, [5, 8, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 8, 5]⟩,
    ⟨3, 5, [5, 8, 11, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 11, 8, 5]⟩,
    ⟨4, 5, [5, 8, 11, 14, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 12, 14, 11, 8, 5]⟩]⟩

private theorem grid49_valid : ValidGrid grid49 (49 * 49) (49 + 7) := by
  decide

private def grid62 : GridTable :=
  ⟨296, 14, 692, [
    ⟨1, 14, [7, 3, 5, 4, 4, 4, 4, 4, 4, 4, 4, 5, 3, 7]⟩,
    ⟨2, 1, [7, 10, 9, 10, 9, 9, 9, 9, 9, 9, 9, 10, 9, 10, 7]⟩,
    ⟨2, 16, [7, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 7]⟩,
    ⟨2, 16, [7, 10, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 10, 7]⟩,
    ⟨3, 1, [7, 10, 16, 13, 14, 14, 14, 14, 14, 14, 14, 14, 13, 16, 10, 7]⟩]⟩

private theorem grid62_valid : ValidGrid grid62 (62 * 62) (62 + 8) := by
  decide

private def grid63 : GridTable :=
  ⟨265, 16, 72, [
    ⟨1, 1, [7, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 7]⟩,
    ⟨2, 1, [7, 10, 7, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 7, 10, 7]⟩,
    ⟨2, 1, [7, 10, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 10, 7]⟩,
    ⟨3, 1, [7, 10, 14, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 11, 14, 10, 7]⟩]⟩

private theorem grid63_valid : ValidGrid grid63 (63 * 63) (63 + 8) := by
  decide

private def grid64 : GridTable :=
  ⟨273, 16, 72, [
    ⟨1, 1, [7, 3, 4, 4, 3, 4, 4, 4, 4, 4, 4, 3, 4, 4, 3, 7]⟩,
    ⟨2, 2, [7, 10, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 10, 7]⟩,
    ⟨3, 1, [7, 10, 14, 11, 13, 12, 12, 12, 12, 12, 12, 12, 12, 13, 11, 14, 10, 7]⟩]⟩

private theorem grid64_valid : ValidGrid grid64 (64 * 64) (64 + 8) := by
  decide

private def grid79 : GridTable :=
  ⟨446, 15, 123, [
    ⟨1, 3, [8, 4, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 4, 8]⟩,
    ⟨2, 1, [8, 12, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 8]⟩,
    ⟨2, 3, [8, 12, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 12, 8]⟩,
    ⟨2, 1, [7, 12, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12, 7]⟩]⟩

private theorem grid79_valid : ValidGrid grid79 (79 * 79) (79 + 9) := by
  decide

private def grid80 : GridTable :=
  ⟨400, 17, 362, [
    ⟨1, 1, [8, 3, 5, 4, 5, 5, 5, 4, 4, 4, 5, 5, 5, 4, 5, 3, 8]⟩,
    ⟨1, 2, [8, 3, 5, 4, 5, 5, 4, 4, 4, 4, 4, 5, 5, 4, 5, 3, 8]⟩,
    ⟨2, 2, [8, 11, 9, 10, 9, 10, 10, 10, 10, 10, 10, 10, 10, 9, 10, 9, 11, 8]⟩,
    ⟨2, 3, [8, 11, 9, 10, 9, 10, 9, 10, 10, 10, 10, 9, 10, 9, 10, 9, 11, 8]⟩,
    ⟨2, 2, [8, 11, 8, 10, 9, 10, 9, 10, 9, 9, 10, 9, 10, 9, 10, 8, 11, 8]⟩,
    ⟨2, 7, [8, 11, 8, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 8, 11, 8]⟩,
    ⟨3, 2, [8, 11, 17, 13, 15, 14, 15, 14, 15, 14, 15, 14, 15, 14, 15, 13, 17, 11, 8]⟩]⟩

private theorem grid80_valid : ValidGrid grid80 (80 * 80) (80 + 9) := by
  decide

private def grid81 : GridTable :=
  ⟨386, 18, 410, [
    ⟨1, 8, [7, 3, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 3, 7]⟩,
    ⟨2, 3, [7, 11, 8, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 8, 11, 7]⟩,
    ⟨2, 11, [7, 11, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 11, 7]⟩,
    ⟨3, 3, [7, 11, 16, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 13, 16, 11, 7]⟩]⟩

private theorem grid81_valid : ValidGrid grid81 (81 * 81) (81 + 9) := by
  decide

private def grid98 : GridTable :=
  ⟨686, 15, 156, [
    ⟨1, 1, [9, 5, 7, 6, 7, 7, 7, 6, 7, 7, 7, 6, 7, 5, 9]⟩,
    ⟨1, 1, [9, 5, 7, 6, 7, 7, 6, 6, 6, 7, 7, 6, 7, 5, 9]⟩,
    ⟨1, 2, [9, 5, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 5, 9]⟩,
    ⟨2, 1, [9, 15, 13, 14, 13, 13, 13, 14, 14, 13, 13, 13, 14, 13, 15, 9]⟩,
    ⟨2, 1, [9, 15, 12, 14, 13, 13, 13, 13, 13, 13, 13, 13, 14, 12, 15, 9]⟩,
    ⟨2, 3, [9, 15, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 12, 15, 9]⟩]⟩

private theorem grid98_valid : ValidGrid grid98 (98 * 98) (98 + 10) := by
  decide

private def grid99 : GridTable :=
  ⟨654, 16, 119, [
    ⟨1, 1, [9, 5, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 5, 9]⟩,
    ⟨1, 2, [9, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 9]⟩,
    ⟨2, 1, [9, 14, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 12, 14, 9]⟩,
    ⟨2, 3, [9, 14, 12, 13, 12, 13, 12, 13, 12, 13, 12, 13, 12, 13, 12, 14, 9]⟩]⟩

private theorem grid99_valid : ValidGrid grid99 (99 * 99) (99 + 10) := by
  decide

private def grid100 : GridTable :=
  ⟨625, 17, 186, [
    ⟨1, 3, [9, 4, 7, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 7, 4, 9]⟩,
    ⟨2, 1, [9, 14, 12, 13, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 12, 14, 9]⟩,
    ⟨2, 2, [9, 14, 11, 13, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 11, 14, 9]⟩,
    ⟨2, 2, [9, 14, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 11, 14, 9]⟩,
    ⟨2, 2, [9, 13, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 11, 13, 9]⟩]⟩

private theorem grid100_valid : ValidGrid grid100 (100 * 100) (100 + 10) := by
  decide

private def grid120 : GridTable :=
  ⟨900, 17, 72, [
    ⟨1, 1, [10, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 10]⟩,
    ⟨1, 1, [10, 6, 7, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 7, 6, 10]⟩,
    ⟨2, 1, [10, 16, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 14, 16, 10]⟩,
    ⟨2, 1, [10, 16, 14, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 14, 16, 10]⟩]⟩

private theorem grid120_valid : ValidGrid grid120 (120 * 120) (120 + 11) := by
  decide

private def grid121 : GridTable :=
  ⟨814, 19, 154, [
    ⟨1, 4, [9, 5, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 5, 9]⟩,
    ⟨2, 1, [9, 15, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 15, 9]⟩,
    ⟨2, 2, [9, 15, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 12, 15, 9]⟩,
    ⟨2, 2, [9, 14, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 12, 14, 9]⟩]⟩

private theorem grid121_valid : ValidGrid grid121 (121 * 121) (121 + 11) := by
  decide

private def grid143 : GridTable :=
  ⟨1203, 18, 40, [
    ⟨1, 1, [11, 7, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 8, 7, 11]⟩,
    ⟨2, 1, [11, 18, 15, 17, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 15, 18, 11]⟩]⟩

private theorem grid143_valid : ValidGrid grid143 (143 * 143) (143 + 12) := by
  decide

private def grid144 : GridTable :=
  ⟨1152, 19, 106, [
    ⟨1, 1, [11, 6, 8, 7, 7, 7, 8, 8, 8, 7, 8, 8, 8, 7, 7, 7, 8, 6, 11]⟩,
    ⟨1, 1, [11, 6, 8, 7, 7, 7, 8, 8, 7, 7, 7, 8, 8, 7, 7, 7, 8, 6, 11]⟩,
    ⟨2, 1, [11, 17, 15, 16, 15, 16, 15, 15, 15, 16, 16, 15, 15, 15, 16, 15, 16, 15, 17, 11]⟩,
    ⟨2, 1, [11, 17, 14, 16, 15, 16, 15, 15, 15, 15, 15, 15, 15, 15, 16, 15, 16, 14, 17, 11]⟩,
    ⟨2, 1, [11, 17, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 14, 17, 11]⟩]⟩

private theorem grid144_valid : ValidGrid grid144 (144 * 144) (144 + 12) := by
  decide

private def grid169 : GridTable :=
  ⟨1587, 19, 144, [
    ⟨1, 2, [12, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 12]⟩,
    ⟨1, 2, [12, 8, 9, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 9, 8, 12]⟩,
    ⟨2, 1, [12, 20, 18, 19, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 18, 20, 12]⟩,
    ⟨2, 1, [12, 20, 17, 19, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 17, 20, 12]⟩,
    ⟨2, 1, [12, 20, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 17, 20, 12]⟩]⟩

private theorem grid169_valid : ValidGrid grid169 (169 * 169) (169 + 13) := by
  decide

theorem table_exists {Q u : ℕ} (h : (Q,u) ∈ exceptionalPairs) :
    ∃ T : GridTable, ValidGrid T (Q*Q) (Q+u) := by
  simp only [exceptionalPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals obtain ⟨rfl, rfl⟩ := h
  · exact ⟨grid2, grid2_valid⟩
  · exact ⟨grid3, grid3_valid⟩
  · exact ⟨grid4, grid4_valid⟩
  · exact ⟨grid5, grid5_valid⟩
  · exact ⟨grid6, grid6_valid⟩
  · exact ⟨grid7, grid7_valid⟩
  · exact ⟨grid8, grid8_valid⟩
  · exact ⟨grid9, grid9_valid⟩
  · exact ⟨grid14, grid14_valid⟩
  · exact ⟨grid15, grid15_valid⟩
  · exact ⟨grid16, grid16_valid⟩
  · exact ⟨grid23, grid23_valid⟩
  · exact ⟨grid24, grid24_valid⟩
  · exact ⟨grid25, grid25_valid⟩
  · exact ⟨grid34, grid34_valid⟩
  · exact ⟨grid35, grid35_valid⟩
  · exact ⟨grid36, grid36_valid⟩
  · exact ⟨grid46, grid46_valid⟩
  · exact ⟨grid47, grid47_valid⟩
  · exact ⟨grid48, grid48_valid⟩
  · exact ⟨grid49, grid49_valid⟩
  · exact ⟨grid62, grid62_valid⟩
  · exact ⟨grid63, grid63_valid⟩
  · exact ⟨grid64, grid64_valid⟩
  · exact ⟨grid79, grid79_valid⟩
  · exact ⟨grid80, grid80_valid⟩
  · exact ⟨grid81, grid81_valid⟩
  · exact ⟨grid98, grid98_valid⟩
  · exact ⟨grid99, grid99_valid⟩
  · exact ⟨grid100, grid100_valid⟩
  · exact ⟨grid120, grid120_valid⟩
  · exact ⟨grid121, grid121_valid⟩
  · exact ⟨grid143, grid143_valid⟩
  · exact ⟨grid144, grid144_valid⟩
  · exact ⟨grid169, grid169_valid⟩

end SidonLindstrom

theorem Conjectures.Goldbach.R32SidonLindstrom : (by
    classical
    have Sidon : Finset ℕ → Prop := fun A =>
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
        Multiset.ofList [a, b] = Multiset.ofList [c, d]
    exact ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → Sidon A →
      A.card ≤ Nat.sqrt N + Nat.sqrt (Nat.sqrt N) + 1) := by
  classical
  dsimp only
  intro N A hA hs
  let Q := N.sqrt+1
  let u := N.sqrt.sqrt+1
  have hQ : 0 < Q := Nat.zero_lt_succ _
  have hu : 0 < u := Nat.zero_lt_succ _
  have hN : N < Q*Q := Nat.lt_succ_sqrt N
  have hlo : (u-1)^2 < Q := by
    simpa [u, Q] using Nat.lt_succ_of_le (Nat.sqrt_le' N.sqrt)
  have hhi : Q ≤ u^2 := Nat.lt_succ_sqrt' N.sqrt
  by_contra! h
  have hm : Q+u ≤ A.card := by dsimp [Q, u]; omega
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hm
  have hB : B ⊆ Finset.Ico 1 (Q*Q) := by
    intro b hb
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_Icc.mp (hA (hBA hb))
    exact Finset.mem_Ico.mpr ⟨hb₁, hb₂.trans_lt hN⟩
  have hS (a : ℕ) (ha : a ∈ B) (b : ℕ) (hb : b ∈ B) (c : ℕ) (hc : c ∈ B)
      (d : ℕ) (hd : d ∈ B) (e : a+b=c+d) := hs a (hBA ha) b (hBA hb) c (hBA hc) d (hBA hd) e
  have hn (i : ℕ) (hi : 0 < i) (hsep : 4*i ≤ Q) :=
    SidonLindstrom.window_numeric hB hS hBcard hi hsep
  rcases SidonLindstrom.number_split hQ hu hlo hhi hn with p | p
  · obtain ⟨T, hT⟩ := SidonLindstrom.table_exists p
    have hBr : B ⊆ Finset.range (Q*Q) :=
      fun _ hb => Finset.mem_range.mpr (Finset.mem_Ico.mp (hB hb)).2
    exact SidonLindstrom.grid_excludes hT hBr hS hBcard
  · have he : B = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      have := Finset.mem_Ico.mp (hB hb)
      simp [p] at this
      omega
    simp [he, p] at hBcard
