import Conjectures.Goldbach.Anon16Fermat5p37.Part5Cyclo
namespace F537Real.Table

def M : ℕ := (8^37-1)/7
def wt (i d : ℕ) : ℕ :=
  let e := i * (d % 19) % 37
  let v := if d % 19 = 0 then 1 else 8^e+8^(37-e)
  if d < 19 then v else 2*M-v
def dec : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,t => if t = 0 then [] else (t % 39 - 1) :: dec n (t/39)
def code (t : ℕ) := dec 10 (t-3000)
def run (u : List ℕ) : ℕ :=
  (((List.range 18).map fun i => (u.map (wt (i+1))).sum).prod) % M
def mag (u : List ℕ) : ℕ :=
  let r := run u
  min r (M-r)
def test (n t : ℕ) : Bool :=
  if t < 3000 then 1 < t && n % t == 0 && t^22 % n != 0
  else
    let v := mag (code t)
    0 < v && v < n*n && v^22 % n == 0
def tests : ℕ → List ℕ → Bool
  | _,[] => true
  | k,t::ts => test (74*(k/2)+73+2*(k % 2)) t && tests (k+1) ts

def Covered (a b : ℕ) : Prop :=
  ∀ k, a ≤ k → k < b → ∃ t, test (74*(k/2)+73+2*(k % 2)) t = true

theorem join {a b c : ℕ} (hab : Covered a b) (hbc : Covered b c) : Covered a c := by
  intro k ha hc
  rcases lt_or_ge k b with h|h
  · exact hab k ha h
  · exact hbc k h hc

theorem valid (ts : List ℕ) {a b : ℕ} (h : tests a ts = true)
    (hl : a + ts.length = b) : Covered a b := by
  subst b
  induction ts generalizing a with
  | nil => intro k hk hk'; simp at hk'; omega
  | cons t ts ih =>
    rw [tests,Bool.and_eq_true] at h
    intro k hk hk'
    rw [List.length_cons] at hk'
    rcases eq_or_lt_of_le hk with rfl|ha
    · exact ⟨t,h.1⟩
    · exact ih h.2 _ ha (by omega)

end F537Real.Table
