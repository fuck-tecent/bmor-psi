import Conjectures.Erdos.P364.Masks

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- Slice1958.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1958 : Screened 1958 1959 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1959 : Screened 1959 1963 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1963 : Screened 1963 1965 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1965 : Screened 1965 1967 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1967 : Screened 1967 1969 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1969 : Screened 1969 1970 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1970 : Screened 1970 1971 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1971 : Screened 1971 1978 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1978 : Screened 1978 1979 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1979 : Screened 1979 1982 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1982 : Screened 1982 1983 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1983 : Screened 1983 1986 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1986 : Screened 1986 1987 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1987 : Screened 1987 1990 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1990 : Screened 1990 1991 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1991 : Screened 1991 1993 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1993 : Screened 1993 1994 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1994 : Screened 1994 1995 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1995 : Screened 1995 1997 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1997 : Screened 1997 2001 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2001 : Screened 2001 2002 :=
  screenPass (by decide +kernel)

theorem slice1958 : Screened 1958 2002 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment1958 segment1959) (Screened.join segment1963 (Screened.join segment1965 segment1967))) (Screened.join (Screened.join segment1969 segment1970) (Screened.join segment1971 (Screened.join segment1978 segment1979)))) (Screened.join (Screened.join (Screened.join segment1982 segment1983) (Screened.join segment1986 (Screened.join segment1987 segment1990))) (Screened.join (Screened.join segment1991 (Screened.join segment1993 segment1994)) (Screened.join segment1995 (Screened.join segment1997 segment2001)))))

end BealWork.Sieve
end

/- Slice2002.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2002 : Screened 2002 2003 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2003 : Screened 2003 2005 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2005 : Screened 2005 2006 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2006 : Screened 2006 2011 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2011 : Screened 2011 2014 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2014 : Screened 2014 2015 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2015 : Screened 2015 2017 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2017 : Screened 2017 2018 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2018 : Screened 2018 2019 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2019 : Screened 2019 2026 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2026 : Screened 2026 2027 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2027 : Screened 2027 2030 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2030 : Screened 2030 2031 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2031 : Screened 2031 2033 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2033 : Screened 2033 2034 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2034 : Screened 2034 2036 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2036 : Screened 2036 2038 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2038 : Screened 2038 2039 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2039 : Screened 2039 2042 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2042 : Screened 2042 2045 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2045 : Screened 2045 2047 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment2047 : Screened 2047 2048 :=
  screenPass (by decide +kernel)

theorem slice2002 : Screened 2002 2048 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment2002 segment2003) (Screened.join segment2005 (Screened.join segment2006 segment2011))) (Screened.join (Screened.join segment2014 (Screened.join segment2015 segment2017)) (Screened.join segment2018 (Screened.join segment2019 segment2026)))) (Screened.join (Screened.join (Screened.join segment2027 segment2030) (Screened.join segment2031 (Screened.join segment2033 segment2034))) (Screened.join (Screened.join segment2036 (Screened.join segment2038 segment2039)) (Screened.join segment2042 (Screened.join segment2045 segment2047)))))

end BealWork.Sieve
end
