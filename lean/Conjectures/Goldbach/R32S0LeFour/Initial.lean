import Conjectures.Goldbach.R32S0LeFour.Sound

namespace FourPrime

def offsets4194304 : List ℕ := [0, 1, 2, 4, 5, 7, 8, 10, 13, 14, 17, 19, 20, 22, 25, 28, 29, 32, 34, 35, 38, 40, 43, 47, 49, 50, 52, 53, 55, 62, 64, 67, 68, 73, 74, 77, 80, 82, 85, 88, 89, 94, 95, 97, 98, 104, 110, 112, 113, 115, 118, 119, 124, 127, 130, 133, 134, 137, 139, 140, 145, 152, 154, 155, 157, 164, 167, 172, 173, 175, 178, 182, 185, 188, 190, 193, 197, 199, 203, 208, 209, 214, 215, 218, 220, 223, 227, 229, 230, 232, 238, 242, 244, 248, 250, 260, 269, 272, 277, 280, 284, 287, 299, 302, 308, 319, 362, 365, 374]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem binary4194304 : BinaryThrough 8388612 := by
  exact binary_of_bits (w := 4194304) (bits := slimSource 4194304 2896) offsets4194304
    (fun _ => slimSource_sound (by decide) (by decide)) (by decide +kernel) (by decide +kernel)

end FourPrime
