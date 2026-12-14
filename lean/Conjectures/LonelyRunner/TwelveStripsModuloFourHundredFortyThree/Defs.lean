import Mathlib

namespace Strip443

def dig (n i : ℕ) : ℕ := n / 65536 ^ i % 65536

def rep : ℕ := (65536 ^ 443 - 1) / 65535

def good (w : ℕ) : Bool :=
  w < 65536 ^ 443 && (w &&& (65024 * rep)) == 0

def kernel (a : ℕ) : ℕ :=
  (List.range 43).foldr (fun j t => 65536 ^ (443 - (a*j % 443)) + t) 0

def conv (w k : ℕ) := w * (1 + 65536 ^ 443) * k / 65536 ^ 443

def check (w k mask c : ℕ) : Bool :=
  c < 32768 && ((conv w k + (32767 - c) * rep) &&& mask) == 0

end Strip443
