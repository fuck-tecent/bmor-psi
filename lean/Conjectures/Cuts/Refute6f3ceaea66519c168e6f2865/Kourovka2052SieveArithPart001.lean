import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052SieveArithPart000
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-
MIT License

Copyright (c) 2026 Sohaib Ali

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

来源 https://github.com/SohaibAli9/math-research
改动：证明分片、导入重定位、冻结声明桥接。
-/
section
namespace Kourovka2052
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def vtRRLL : VTree := (.node 3675 (.node 539 (.node 427 (.node 411 .leaf .leaf) (.node 475 .leaf .leaf)) (.node 3675 (.node 875 .leaf .leaf) .leaf)) (.node 3465 (.node 825 (.node 441 (.node 105 .leaf .leaf) .leaf) (.node 3465 .leaf .leaf)) (.node 3249 (.node 209 (.node 65 (.node 49 .leaf .leaf) (.node 81 .leaf .leaf)) (.node 513 (.node 369 .leaf .leaf) (.node 3249 .leaf .leaf))) (.node 3159 (.node 327 (.node 167 (.node 87 (.node 39 (.node 23 (.node 7 .leaf .leaf) .leaf) (.node 71 (.node 55 .leaf .leaf) .leaf)) (.node 135 (.node 119 (.node 103 .leaf .leaf) .leaf) (.node 151 .leaf .leaf))) (.node 247 (.node 215 (.node 199 (.node 183 .leaf .leaf) .leaf) (.node 231 .leaf .leaf)) (.node 295 (.node 279 (.node 263 .leaf .leaf) .leaf) (.node 311 .leaf .leaf)))) (.node 503 (.node 423 (.node 375 (.node 359 (.node 343 .leaf .leaf) .leaf) (.node 407 (.node 391 .leaf .leaf) .leaf)) (.node 471 (.node 455 (.node 439 .leaf .leaf) .leaf) (.node 487 .leaf .leaf))) (.node 663 (.node 551 (.node 535 (.node 519 .leaf .leaf) .leaf) (.node 567 .leaf .leaf)) (.node 1287 (.node 1079 (.node 871 .leaf .leaf) .leaf) (.node 3159 .leaf .leaf))))) (.node 3135 (.node 399 (.node 351 (.node 63 .leaf .leaf) .leaf) (.node 3135 (.node 495 .leaf .leaf) .leaf)) .leaf .leaf) (.node 3211 (.node 3211 .leaf .leaf) .leaf .leaf)) (.node 3441 (.node 481 (.node 465 (.node 385 .leaf .leaf) .leaf) (.node 3441 .leaf .leaf)) (.node 3375 (.node 287 (.node 143 (.node 79 (.node 47 (.node 31 (.node 15 .leaf .leaf) .leaf) (.node 63 .leaf .leaf)) (.node 111 (.node 95 .leaf .leaf) (.node 127 .leaf .leaf))) (.node 223 (.node 191 (.node 175 (.node 159 .leaf .leaf) .leaf) (.node 207 .leaf .leaf)) (.node 255 (.node 239 .leaf .leaf) (.node 271 .leaf .leaf)))) (.node 431 (.node 367 (.node 335 (.node 319 (.node 303 .leaf .leaf) .leaf) (.node 351 .leaf .leaf)) (.node 399 (.node 383 .leaf .leaf) (.node 415 .leaf .leaf))) (.node 495 (.node 463 (.node 447 .leaf .leaf) (.node 479 .leaf .leaf)) (.node 1375 (.node 783 .leaf .leaf) (.node 3375 .leaf .leaf))))) .leaf .leaf) .leaf)) (.node 3591 (.node 407 (.node 87 (.node 55 (.node 39 .leaf .leaf) (.node 71 .leaf .leaf)) (.node 135 (.node 119 .leaf .leaf) (.node 231 .leaf .leaf))) (.node 567 (.node 455 (.node 423 .leaf .leaf) (.node 551 .leaf .leaf)) (.node 1463 (.node 855 .leaf .leaf) (.node 3591 .leaf .leaf)))) (.node 3483 (.node 411 (.node 187 (.node 171 (.node 43 .leaf .leaf) .leaf) (.node 395 .leaf .leaf)) (.node 1419 (.node 731 (.node 459 .leaf .leaf) .leaf) (.node 3483 .leaf .leaf))) (.node 3477 (.node 549 (.node 437 (.node 389 .leaf .leaf) .leaf) (.node 3477 .leaf .leaf)) .leaf .leaf) (.node 3549 (.node 429 (.node 397 (.node 93 (.node 29 .leaf .leaf) .leaf) (.node 413 .leaf .leaf)) (.node 845 (.node 637 .leaf .leaf) (.node 3549 .leaf .leaf))) .leaf .leaf)) (.node 3645 (.node 445 (.node 125 (.node 61 (.node 29 (.node 13 .leaf .leaf) (.node 45 .leaf .leaf)) (.node 93 (.node 77 .leaf .leaf) (.node 109 .leaf .leaf))) (.node 189 (.node 157 (.node 141 .leaf .leaf) (.node 173 .leaf .leaf)) (.node 285 (.node 205 .leaf .leaf) (.node 365 .leaf .leaf)))) (.node 1085 (.node 765 (.node 605 (.node 525 .leaf .leaf) (.node 685 .leaf .leaf)) (.node 925 (.node 845 .leaf .leaf) (.node 1005 .leaf .leaf))) (.node 1405 (.node 1245 (.node 1165 .leaf .leaf) (.node 1325 .leaf .leaf)) (.node 3645 (.node 1485 .leaf .leaf) .leaf)))) (.node 3627 (.node 507 (.node 411 (.node 91 .leaf .leaf) .leaf) (.node 3627 (.node 651 .leaf .leaf) .leaf)) .leaf .leaf) .leaf))) (.node 3999 (.node 559 (.node 527 (.node 447 .leaf .leaf) .leaf) (.node 3999 .leaf .leaf)) (.node 3885 (.node 925 (.node 525 (.node 445 .leaf .leaf) .leaf) (.node 3885 .leaf .leaf)) (.node 3819 (.node 603 (.node 475 (.node 427 .leaf .leaf) .leaf) (.node 3819 .leaf .leaf)) (.node 3705 (.node 665 (.node 585 (.node 425 .leaf .leaf) .leaf) (.node 3705 .leaf .leaf)) .leaf .leaf) (.node 3843 (.node 483 (.node 435 (.node 115 .leaf .leaf) .leaf) (.node 3843 (.node 915 .leaf .leaf) .leaf)) .leaf .leaf)) (.node 3993 (.node 249 (.node 121 (.node 57 (.node 25 (.node 9 .leaf .leaf) (.node 41 .leaf .leaf)) (.node 89 (.node 73 .leaf .leaf) (.node 105 .leaf .leaf))) (.node 185 (.node 153 (.node 137 .leaf .leaf) (.node 169 .leaf .leaf)) (.node 217 (.node 201 .leaf .leaf) (.node 233 .leaf .leaf)))) (.node 377 (.node 313 (.node 281 (.node 265 .leaf .leaf) (.node 297 .leaf .leaf)) (.node 345 (.node 329 .leaf .leaf) (.node 361 .leaf .leaf))) (.node 441 (.node 409 (.node 393 .leaf .leaf) (.node 425 .leaf .leaf)) (.node 473 (.node 457 .leaf .leaf) (.node 3993 .leaf .leaf))))) (.node 3969 (.node 273 (.node 161 (.node 113 (.node 97 (.node 49 .leaf .leaf) .leaf) (.node 145 (.node 129 .leaf .leaf) .leaf)) (.node 209 (.node 193 (.node 177 .leaf .leaf) .leaf) (.node 225 .leaf .leaf))) (.node 609 (.node 465 (.node 449 (.node 385 .leaf .leaf) .leaf) (.node 513 (.node 497 .leaf .leaf) .leaf)) (.node 1617 (.node 945 (.node 833 .leaf .leaf) .leaf) (.node 3969 .leaf .leaf)))) .leaf .leaf) .leaf)) (.node 4185 (.node 505 (.node 153 (.node 121 (.node 73 .leaf .leaf) .leaf) (.node 297 .leaf .leaf)) (.node 1705 (.node 585 .leaf .leaf) (.node 4185 .leaf .leaf))) (.node 4125 (.node 429 (.node 189 (.node 77 (.node 29 .leaf .leaf) .leaf) (.node 253 (.node 237 .leaf .leaf) .leaf)) (.node 957 (.node 605 (.node 525 .leaf .leaf) .leaf) (.node 4125 .leaf .leaf))) (.node 4107 (.node 555 (.node 459 .leaf .leaf) (.node 4107 .leaf .leaf)) .leaf .leaf) .leaf) (.node 4305 (.node 1025 (.node 273 (.node 65 .leaf .leaf) .leaf) (.node 4305 .leaf .leaf)) (.node 4275 (.node 483 (.node 99 (.node 83 .leaf .leaf) (.node 275 .leaf .leaf)) (.node 675 (.node 627 .leaf .leaf) (.node 4275 .leaf .leaf))) .leaf .leaf) .leaf))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def vtRRLR : VTree := (.node 5005 (.node 5005 (.node 637 .leaf .leaf) .leaf) (.node 4719 (.node 847 (.node 559 (.node 527 .leaf .leaf) .leaf) (.node 4719 .leaf .leaf)) (.node 4557 (.node 637 (.node 525 (.node 509 .leaf .leaf) (.node 589 .leaf .leaf)) (.node 4557 (.node 1085 .leaf .leaf) .leaf)) (.node 4455 (.node 231 (.node 119 (.node 55 (.node 7 .leaf .leaf) .leaf) (.node 183 .leaf .leaf)) (.node 1815 (.node 935 (.node 567 .leaf .leaf) .leaf) (.node 4455 .leaf .leaf))) (.node 4335 (.node 4335 (.node 495 .leaf .leaf) .leaf) .leaf .leaf) (.node 4515 (.node 595 (.node 195 (.node 115 .leaf .leaf) (.node 515 .leaf .leaf)) (.node 4515 (.node 1075 .leaf .leaf) .leaf)) .leaf .leaf)) (.node 4617 (.node 297 (.node 137 (.node 73 (.node 41 (.node 9 .leaf .leaf) (.node 57 .leaf .leaf)) (.node 105 (.node 89 .leaf .leaf) (.node 121 .leaf .leaf))) (.node 249 (.node 217 (.node 153 .leaf .leaf) (.node 233 .leaf .leaf)) (.node 281 (.node 265 .leaf .leaf) .leaf))) (.node 665 (.node 553 (.node 521 (.node 361 .leaf .leaf) (.node 537 .leaf .leaf)) (.node 585 (.node 569 .leaf .leaf) .leaf)) (.node 1577 (.node 969 (.node 729 .leaf .leaf) (.node 1273 .leaf .leaf)) (.node 4617 (.node 1881 .leaf .leaf) .leaf)))) (.node 4563 (.node 435 (.node 211 (.node 99 (.node 51 (.node 19 (.node 3 .leaf .leaf) (.node 35 .leaf .leaf)) (.node 83 (.node 67 .leaf .leaf) .leaf)) (.node 163 (.node 131 (.node 115 .leaf .leaf) (.node 147 .leaf .leaf)) (.node 195 (.node 179 .leaf .leaf) .leaf))) (.node 323 (.node 275 (.node 243 (.node 227 .leaf .leaf) (.node 259 .leaf .leaf)) (.node 307 (.node 291 .leaf .leaf) .leaf)) (.node 387 (.node 355 (.node 339 .leaf .leaf) (.node 371 .leaf .leaf)) (.node 419 (.node 403 .leaf .leaf) .leaf)))) (.node 659 (.node 547 (.node 499 (.node 467 (.node 451 .leaf .leaf) (.node 483 .leaf .leaf)) (.node 531 (.node 515 .leaf .leaf) .leaf)) (.node 611 (.node 579 (.node 563 .leaf .leaf) (.node 595 .leaf .leaf)) (.node 643 (.node 627 .leaf .leaf) .leaf))) (.node 771 (.node 723 (.node 691 (.node 675 .leaf .leaf) (.node 707 .leaf .leaf)) (.node 755 (.node 739 .leaf .leaf) .leaf)) (.node 819 (.node 803 (.node 787 .leaf .leaf) .leaf) (.node 4563 (.node 1859 .leaf .leaf) .leaf))))) .leaf .leaf) .leaf)) (.node 4773 (.node 645 (.node 629 (.node 533 .leaf .leaf) .leaf) (.node 4773 .leaf .leaf)) (.node 4761 (.node 4761 (.node 537 .leaf .leaf) .leaf) (.node 4725 (.node 693 (.node 533 (.node 165 (.node 149 .leaf .leaf) .leaf) (.node 581 (.node 549 .leaf .leaf) .leaf)) (.node 1925 (.node 1125 (.node 725 .leaf .leaf) .leaf) (.node 4725 .leaf .leaf))) .leaf .leaf) .leaf) (.node 4913 (.node 161 (.node 81 (.node 33 (.node 17 (.node 1 .leaf .leaf) .leaf) (.node 65 (.node 49 .leaf .leaf) .leaf)) (.node 129 (.node 113 (.node 97 .leaf .leaf) .leaf) (.node 145 .leaf .leaf))) (.node 257 (.node 209 (.node 193 (.node 177 .leaf .leaf) .leaf) (.node 241 (.node 225 .leaf .leaf) .leaf)) (.node 305 (.node 289 (.node 273 .leaf .leaf) .leaf) (.node 4913 .leaf .leaf)))) (.node 4875 (.node 555 (.node 203 (.node 139 (.node 91 .leaf .leaf) .leaf) (.node 507 (.node 299 .leaf .leaf) .leaf)) (.node 1131 (.node 875 (.node 715 .leaf .leaf) .leaf) (.node 4875 .leaf .leaf))) .leaf .leaf) .leaf))) (.node 6105 (.node 777 (.node 681 (.node 105 .leaf .leaf) .leaf) (.node 6105 (.node 825 .leaf .leaf) .leaf)) (.node 5589 (.node 1541 (.node 805 (.node 437 (.node 69 .leaf .leaf) .leaf) (.node 1173 .leaf .leaf)) (.node 2277 (.node 1909 .leaf .leaf) (.node 5589 .leaf .leaf))) (.node 5103 (.node 687 (.node 351 (.node 175 (.node 95 (.node 47 (.node 31 (.node 15 .leaf .leaf) .leaf) (.node 79 (.node 63 .leaf .leaf) .leaf)) (.node 143 (.node 127 (.node 111 .leaf .leaf) .leaf) (.node 159 .leaf .leaf))) (.node 271 (.node 223 (.node 207 (.node 191 .leaf .leaf) .leaf) (.node 255 (.node 239 .leaf .leaf) .leaf)) (.node 319 (.node 303 (.node 287 .leaf .leaf) .leaf) (.node 335 .leaf .leaf)))) (.node 527 (.node 447 (.node 399 (.node 383 (.node 367 .leaf .leaf) .leaf) (.node 431 (.node 415 .leaf .leaf) .leaf)) (.node 495 (.node 479 (.node 463 .leaf .leaf) .leaf) (.node 511 .leaf .leaf))) (.node 607 (.node 575 (.node 559 (.node 543 .leaf .leaf) .leaf) (.node 591 .leaf .leaf)) (.node 655 (.node 639 (.node 623 .leaf .leaf) .leaf) (.node 671 .leaf .leaf))))) (.node 1039 (.node 863 (.node 783 (.node 735 (.node 719 (.node 703 .leaf .leaf) .leaf) (.node 767 (.node 751 .leaf .leaf) .leaf)) (.node 831 (.node 815 (.node 799 .leaf .leaf) .leaf) (.node 847 .leaf .leaf))) (.node 959 (.node 911 (.node 895 (.node 879 .leaf .leaf) .leaf) (.node 943 (.node 927 .leaf .leaf) .leaf)) (.node 1007 (.node 991 (.node 975 .leaf .leaf) .leaf) (.node 1023 .leaf .leaf)))) (.node 1215 (.node 1135 (.node 1087 (.node 1071 (.node 1055 .leaf .leaf) .leaf) (.node 1119 (.node 1103 .leaf .leaf) .leaf)) (.node 1183 (.node 1167 (.node 1151 .leaf .leaf) .leaf) (.node 1199 .leaf .leaf))) (.node 1743 (.node 1519 (.node 1407 (.node 1295 .leaf .leaf) .leaf) (.node 1631 .leaf .leaf)) (.node 2079 (.node 1967 (.node 1855 .leaf .leaf) .leaf) (.node 5103 .leaf .leaf)))))) (.node 5031 (.node 663 (.node 567 (.node 119 .leaf .leaf) .leaf) (.node 5031 (.node 903 .leaf .leaf) .leaf)) .leaf .leaf) (.node 5145 (.node 665 (.node 345 (.node 185 (.node 105 (.node 25 .leaf .leaf) .leaf) (.node 265 .leaf .leaf)) (.node 505 (.node 425 .leaf .leaf) (.node 585 .leaf .leaf))) (.node 1065 (.node 905 (.node 825 (.node 745 .leaf .leaf) .leaf) (.node 985 .leaf .leaf)) (.node 1225 (.node 1145 .leaf .leaf) (.node 5145 .leaf .leaf)))) .leaf .leaf)) (.node 6075 (.node 491 (.node 251 (.node 123 (.node 59 (.node 27 (.node 11 .leaf .leaf) (.node 43 .leaf .leaf)) (.node 91 (.node 75 .leaf .leaf) (.node 107 .leaf .leaf))) (.node 187 (.node 155 (.node 139 .leaf .leaf) (.node 171 .leaf .leaf)) (.node 219 (.node 203 .leaf .leaf) (.node 235 .leaf .leaf)))) (.node 379 (.node 315 (.node 283 (.node 267 .leaf .leaf) (.node 299 .leaf .leaf)) (.node 347 (.node 331 .leaf .leaf) (.node 363 .leaf .leaf))) (.node 443 (.node 411 (.node 395 .leaf .leaf) (.node 427 .leaf .leaf)) (.node 475 (.node 459 .leaf .leaf) .leaf)))) (.node 747 (.node 619 (.node 555 (.node 523 (.node 507 .leaf .leaf) (.node 539 .leaf .leaf)) (.node 587 (.node 571 .leaf .leaf) (.node 603 .leaf .leaf))) (.node 683 (.node 651 (.node 635 .leaf .leaf) (.node 667 .leaf .leaf)) (.node 715 (.node 699 .leaf .leaf) (.node 731 .leaf .leaf)))) (.node 875 (.node 811 (.node 779 (.node 763 .leaf .leaf) (.node 795 .leaf .leaf)) (.node 843 (.node 827 .leaf .leaf) (.node 859 .leaf .leaf))) (.node 2075 (.node 1275 (.node 891 .leaf .leaf) (.node 1675 .leaf .leaf)) (.node 6075 (.node 2475 .leaf .leaf) .leaf))))) (.node 5625 (.node 457 (.node 233 (.node 121 (.node 57 (.node 25 (.node 9 .leaf .leaf) (.node 41 .leaf .leaf)) (.node 89 (.node 73 .leaf .leaf) (.node 105 .leaf .leaf))) (.node 185 (.node 153 (.node 137 .leaf .leaf) (.node 169 .leaf .leaf)) (.node 217 (.node 201 .leaf .leaf) .leaf))) (.node 345 (.node 297 (.node 265 (.node 249 .leaf .leaf) (.node 281 .leaf .leaf)) (.node 329 (.node 313 .leaf .leaf) .leaf)) (.node 409 (.node 377 (.node 361 .leaf .leaf) (.node 393 .leaf .leaf)) (.node 441 (.node 425 .leaf .leaf) .leaf)))) (.node 697 (.node 585 (.node 521 (.node 489 (.node 473 .leaf .leaf) (.node 505 .leaf .leaf)) (.node 553 (.node 537 .leaf .leaf) (.node 569 .leaf .leaf))) (.node 649 (.node 617 (.node 601 .leaf .leaf) (.node 633 .leaf .leaf)) (.node 681 (.node 665 .leaf .leaf) .leaf))) (.node 809 (.node 761 (.node 729 (.node 713 .leaf .leaf) (.node 745 .leaf .leaf)) (.node 793 (.node 777 .leaf .leaf) .leaf)) (.node 1161 (.node 873 (.node 825 .leaf .leaf) (.node 1017 .leaf .leaf)) (.node 5625 (.node 1305 .leaf .leaf) .leaf))))) .leaf .leaf) .leaf)) (.node 6561 (.node 1345 (.node 673 (.node 337 (.node 161 (.node 81 (.node 33 (.node 17 (.node 1 .leaf .leaf) .leaf) (.node 65 (.node 49 .leaf .leaf) .leaf)) (.node 129 (.node 113 (.node 97 .leaf .leaf) .leaf) (.node 145 .leaf .leaf))) (.node 257 (.node 209 (.node 193 (.node 177 .leaf .leaf) .leaf) (.node 241 (.node 225 .leaf .leaf) .leaf)) (.node 305 (.node 289 (.node 273 .leaf .leaf) .leaf) (.node 321 .leaf .leaf)))) (.node 513 (.node 433 (.node 385 (.node 369 (.node 353 .leaf .leaf) .leaf) (.node 417 (.node 401 .leaf .leaf) .leaf)) (.node 481 (.node 465 (.node 449 .leaf .leaf) .leaf) (.node 497 .leaf .leaf))) (.node 593 (.node 561 (.node 545 (.node 529 .leaf .leaf) .leaf) (.node 577 .leaf .leaf)) (.node 641 (.node 625 (.node 609 .leaf .leaf) .leaf) (.node 657 .leaf .leaf))))) (.node 1009 (.node 849 (.node 769 (.node 721 (.node 705 (.node 689 .leaf .leaf) .leaf) (.node 753 (.node 737 .leaf .leaf) .leaf)) (.node 817 (.node 801 (.node 785 .leaf .leaf) .leaf) (.node 833 .leaf .leaf))) (.node 929 (.node 897 (.node 881 (.node 865 .leaf .leaf) .leaf) (.node 913 .leaf .leaf)) (.node 977 (.node 961 (.node 945 .leaf .leaf) .leaf) (.node 993 .leaf .leaf)))) (.node 1185 (.node 1105 (.node 1057 (.node 1041 (.node 1025 .leaf .leaf) .leaf) (.node 1089 (.node 1073 .leaf .leaf) .leaf)) (.node 1153 (.node 1137 (.node 1121 .leaf .leaf) .leaf) (.node 1169 .leaf .leaf))) (.node 1265 (.node 1233 (.node 1217 (.node 1201 .leaf .leaf) .leaf) (.node 1249 .leaf .leaf)) (.node 1313 (.node 1297 (.node 1281 .leaf .leaf) .leaf) (.node 1329 .leaf .leaf)))))) (.node 2033 (.node 1697 (.node 1521 (.node 1441 (.node 1393 (.node 1377 (.node 1361 .leaf .leaf) .leaf) (.node 1425 (.node 1409 .leaf .leaf) .leaf)) (.node 1489 (.node 1473 (.node 1457 .leaf .leaf) .leaf) (.node 1505 .leaf .leaf))) (.node 1617 (.node 1569 (.node 1553 (.node 1537 .leaf .leaf) .leaf) (.node 1601 (.node 1585 .leaf .leaf) .leaf)) (.node 1665 (.node 1649 (.node 1633 .leaf .leaf) .leaf) (.node 1681 .leaf .leaf)))) (.node 1873 (.node 1793 (.node 1745 (.node 1729 (.node 1713 .leaf .leaf) .leaf) (.node 1777 (.node 1761 .leaf .leaf) .leaf)) (.node 1841 (.node 1825 (.node 1809 .leaf .leaf) .leaf) (.node 1857 .leaf .leaf))) (.node 1953 (.node 1921 (.node 1905 (.node 1889 .leaf .leaf) .leaf) (.node 1937 .leaf .leaf)) (.node 2001 (.node 1985 (.node 1969 .leaf .leaf) .leaf) (.node 2017 .leaf .leaf))))) (.node 2369 (.node 2209 (.node 2129 (.node 2081 (.node 2065 (.node 2049 .leaf .leaf) .leaf) (.node 2113 (.node 2097 .leaf .leaf) .leaf)) (.node 2177 (.node 2161 (.node 2145 .leaf .leaf) .leaf) (.node 2193 .leaf .leaf))) (.node 2289 (.node 2257 (.node 2241 (.node 2225 .leaf .leaf) .leaf) (.node 2273 .leaf .leaf)) (.node 2337 (.node 2321 (.node 2305 .leaf .leaf) .leaf) (.node 2353 .leaf .leaf)))) (.node 2545 (.node 2465 (.node 2417 (.node 2401 (.node 2385 .leaf .leaf) .leaf) (.node 2449 (.node 2433 .leaf .leaf) .leaf)) (.node 2513 (.node 2497 (.node 2481 .leaf .leaf) .leaf) (.node 2529 .leaf .leaf))) (.node 2625 (.node 2593 (.node 2577 (.node 2561 .leaf .leaf) .leaf) (.node 2609 .leaf .leaf)) (.node 2673 (.node 2657 (.node 2641 .leaf .leaf) .leaf) (.node 6561 .leaf .leaf))))))) (.node 6435 (.node 819 (.node 723 (.node 147 .leaf .leaf) .leaf) (.node 6435 (.node 1155 .leaf .leaf) .leaf)) (.node 6327 (.node 407 (.node 119 (.node 103 (.node 87 .leaf .leaf) .leaf) (.node 247 (.node 135 .leaf .leaf) .leaf)) (.node 999 (.node 855 (.node 711 .leaf .leaf) .leaf) (.node 6327 .leaf .leaf))) .leaf .leaf) .leaf) (.node 6615 (.node 1015 (.node 775 (.node 375 (.node 295 .leaf .leaf) .leaf) (.node 855 .leaf .leaf)) (.node 2695 (.node 1575 .leaf .leaf) (.node 6615 .leaf .leaf))) (.node 6591 (.node 607 (.node 303 (.node 159 (.node 79 (.node 47 (.node 31 (.node 15 .leaf .leaf) .leaf) (.node 63 .leaf .leaf)) (.node 127 (.node 111 (.node 95 .leaf .leaf) .leaf) (.node 143 .leaf .leaf))) (.node 239 (.node 207 (.node 191 (.node 175 .leaf .leaf) .leaf) (.node 223 .leaf .leaf)) (.node 271 (.node 255 .leaf .leaf) (.node 287 .leaf .leaf)))) (.node 463 (.node 383 (.node 351 (.node 335 (.node 319 .leaf .leaf) .leaf) (.node 367 .leaf .leaf)) (.node 431 (.node 415 (.node 399 .leaf .leaf) .leaf) (.node 447 .leaf .leaf))) (.node 543 (.node 511 (.node 495 (.node 479 .leaf .leaf) .leaf) (.node 527 .leaf .leaf)) (.node 575 (.node 559 .leaf .leaf) (.node 591 .leaf .leaf))))) (.node 911 (.node 767 (.node 687 (.node 655 (.node 639 (.node 623 .leaf .leaf) .leaf) (.node 671 .leaf .leaf)) (.node 735 (.node 719 (.node 703 .leaf .leaf) .leaf) (.node 751 .leaf .leaf))) (.node 847 (.node 815 (.node 799 (.node 783 .leaf .leaf) .leaf) (.node 831 .leaf .leaf)) (.node 879 (.node 863 .leaf .leaf) (.node 895 .leaf .leaf)))) (.node 1071 (.node 991 (.node 959 (.node 943 (.node 927 .leaf .leaf) .leaf) (.node 975 .leaf .leaf)) (.node 1039 (.node 1023 (.node 1007 .leaf .leaf) .leaf) (.node 1055 .leaf .leaf))) (.node 1151 (.node 1119 (.node 1103 (.node 1087 .leaf .leaf) .leaf) (.node 1135 .leaf .leaf)) (.node 1183 (.node 1167 .leaf .leaf) (.node 6591 .leaf .leaf)))))) .leaf .leaf) .leaf))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def vtRRRL : VTree := (.node 7623 (.node 903 (.node 855 (.node 215 .leaf .leaf) .leaf) (.node 7623 (.node 1815 .leaf .leaf) .leaf)) (.node 7125 (.node 741 (.node 197 (.node 133 (.node 117 .leaf .leaf) .leaf) (.node 437 (.node 261 .leaf .leaf) .leaf)) (.node 1125 (.node 1045 (.node 805 .leaf .leaf) .leaf) (.node 7125 (.node 1653 .leaf .leaf) .leaf))) (.node 6897 (.node 1089 (.node 817 (.node 769 .leaf .leaf) .leaf) (.node 6897 .leaf .leaf)) (.node 6859 (.node 203 (.node 107 (.node 59 (.node 27 (.node 11 .leaf .leaf) (.node 43 .leaf .leaf)) (.node 91 (.node 75 .leaf .leaf) .leaf)) (.node 155 (.node 139 (.node 123 .leaf .leaf) .leaf) (.node 187 (.node 171 .leaf .leaf) .leaf))) (.node 315 (.node 267 (.node 235 (.node 219 .leaf .leaf) (.node 251 .leaf .leaf)) (.node 299 (.node 283 .leaf .leaf) .leaf)) (.node 363 (.node 347 (.node 331 .leaf .leaf) .leaf) (.node 6859 (.node 379 .leaf .leaf) .leaf)))) (.node 6825 (.node 1001 (.node 793 (.node 777 (.node 761 .leaf .leaf) .leaf) (.node 825 .leaf .leaf)) (.node 1625 (.node 1225 .leaf .leaf) (.node 6825 .leaf .leaf))) .leaf .leaf) (.node 6875 (.node 395 (.node 187 (.node 91 (.node 43 (.node 11 .leaf .leaf) .leaf) (.node 155 (.node 107 .leaf .leaf) .leaf)) (.node 347 (.node 299 (.node 203 .leaf .leaf) .leaf) (.node 363 .leaf .leaf))) (.node 1067 (.node 875 (.node 715 (.node 539 .leaf .leaf) .leaf) (.node 891 .leaf .leaf)) (.node 1595 (.node 1419 (.node 1243 .leaf .leaf) .leaf) (.node 6875 .leaf .leaf)))) .leaf .leaf)) (.node 6993 (.node 785 (.node 161 (.node 113 (.node 65 (.node 49 .leaf .leaf) .leaf) (.node 129 .leaf .leaf)) (.node 225 (.node 209 .leaf .leaf) (.node 273 .leaf .leaf))) (.node 1073 (.node 833 (.node 801 .leaf .leaf) (.node 945 .leaf .leaf)) (.node 2849 (.node 1665 .leaf .leaf) (.node 6993 .leaf .leaf)))) (.node 6975 (.node 495 (.node 255 (.node 143 (.node 63 .leaf .leaf) .leaf) (.node 303 .leaf .leaf)) (.node 1023 (.node 975 (.node 783 .leaf .leaf) .leaf) (.node 6975 .leaf .leaf))) .leaf .leaf) .leaf)) (.node 7533 (.node 845 (.node 365 (.node 205 (.node 93 (.node 13 .leaf .leaf) (.node 189 .leaf .leaf)) (.node 349 (.node 221 .leaf .leaf) .leaf)) (.node 413 (.node 397 (.node 381 .leaf .leaf) .leaf) (.node 589 (.node 429 .leaf .leaf) .leaf))) (.node 1085 (.node 893 (.node 877 (.node 861 .leaf .leaf) .leaf) (.node 1053 (.node 909 .leaf .leaf) .leaf)) (.node 2573 (.node 2077 (.node 1581 .leaf .leaf) .leaf) (.node 7533 (.node 3069 .leaf .leaf) .leaf)))) (.node 7371 (.node 427 (.node 219 (.node 123 (.node 75 (.node 59 (.node 43 .leaf .leaf) .leaf) (.node 107 (.node 91 .leaf .leaf) .leaf)) (.node 171 (.node 155 (.node 139 .leaf .leaf) .leaf) (.node 203 (.node 187 .leaf .leaf) .leaf))) (.node 315 (.node 267 (.node 251 (.node 235 .leaf .leaf) .leaf) (.node 299 (.node 283 .leaf .leaf) .leaf)) (.node 379 (.node 363 (.node 347 .leaf .leaf) .leaf) (.node 411 (.node 395 .leaf .leaf) .leaf)))) (.node 875 (.node 651 (.node 475 (.node 459 (.node 443 .leaf .leaf) .leaf) (.node 539 (.node 507 .leaf .leaf) .leaf)) (.node 827 (.node 763 (.node 715 .leaf .leaf) .leaf) (.node 859 (.node 843 .leaf .leaf) .leaf))) (.node 1211 (.node 987 (.node 923 (.node 891 .leaf .leaf) .leaf) (.node 1131 (.node 1099 .leaf .leaf) .leaf)) (.node 1755 (.node 1547 (.node 1323 .leaf .leaf) .leaf) (.node 7371 (.node 3003 .leaf .leaf) .leaf))))) (.node 7203 (.node 867 (.node 435 (.node 211 (.node 99 (.node 51 (.node 19 (.node 3 .leaf .leaf) (.node 35 .leaf .leaf)) (.node 83 (.node 67 .leaf .leaf) .leaf)) (.node 163 (.node 131 (.node 115 .leaf .leaf) (.node 147 .leaf .leaf)) (.node 195 (.node 179 .leaf .leaf) .leaf))) (.node 323 (.node 275 (.node 243 (.node 227 .leaf .leaf) (.node 259 .leaf .leaf)) (.node 307 (.node 291 .leaf .leaf) .leaf)) (.node 387 (.node 355 (.node 339 .leaf .leaf) (.node 371 .leaf .leaf)) (.node 419 (.node 403 .leaf .leaf) .leaf)))) (.node 659 (.node 547 (.node 499 (.node 467 (.node 451 .leaf .leaf) (.node 483 .leaf .leaf)) (.node 531 (.node 515 .leaf .leaf) .leaf)) (.node 611 (.node 579 (.node 563 .leaf .leaf) (.node 595 .leaf .leaf)) (.node 643 (.node 627 .leaf .leaf) .leaf))) (.node 771 (.node 723 (.node 691 (.node 675 .leaf .leaf) (.node 707 .leaf .leaf)) (.node 755 (.node 739 .leaf .leaf) .leaf)) (.node 819 (.node 803 (.node 787 .leaf .leaf) .leaf) (.node 851 (.node 835 .leaf .leaf) .leaf))))) (.node 1315 (.node 1091 (.node 979 (.node 931 (.node 899 (.node 883 .leaf .leaf) (.node 915 .leaf .leaf)) (.node 963 (.node 947 .leaf .leaf) .leaf)) (.node 1043 (.node 1011 (.node 995 .leaf .leaf) (.node 1027 .leaf .leaf)) (.node 1075 (.node 1059 .leaf .leaf) .leaf))) (.node 1203 (.node 1155 (.node 1123 (.node 1107 .leaf .leaf) (.node 1139 .leaf .leaf)) (.node 1187 (.node 1171 .leaf .leaf) .leaf)) (.node 1267 (.node 1235 (.node 1219 .leaf .leaf) (.node 1251 .leaf .leaf)) (.node 1299 (.node 1283 .leaf .leaf) .leaf)))) (.node 1539 (.node 1427 (.node 1379 (.node 1347 (.node 1331 .leaf .leaf) (.node 1363 .leaf .leaf)) (.node 1411 (.node 1395 .leaf .leaf) .leaf)) (.node 1491 (.node 1459 (.node 1443 .leaf .leaf) (.node 1475 .leaf .leaf)) (.node 1523 (.node 1507 .leaf .leaf) .leaf))) (.node 1651 (.node 1603 (.node 1571 (.node 1555 .leaf .leaf) (.node 1587 .leaf .leaf)) (.node 1635 (.node 1619 .leaf .leaf) .leaf)) (.node 1699 (.node 1683 (.node 1667 .leaf .leaf) .leaf) (.node 7203 (.node 1715 .leaf .leaf) .leaf)))))) .leaf .leaf) (.node 7425 (.node 945 (.node 385 (.node 369 (.node 193 .leaf .leaf) .leaf) (.node 913 .leaf .leaf)) (.node 3025 (.node 1089 .leaf .leaf) (.node 7425 .leaf .leaf))) .leaf .leaf)) (.node 7581 (.node 1197 (.node 861 (.node 845 .leaf .leaf) (.node 893 .leaf .leaf)) (.node 7581 (.node 1805 .leaf .leaf) .leaf)) (.node 7569 (.node 7569 (.node 849 .leaf .leaf) .leaf) .leaf .leaf) .leaf))) (.node 9261 (.node 1133 (.node 573 (.node 285 (.node 141 (.node 77 (.node 45 (.node 29 (.node 13 .leaf .leaf) .leaf) (.node 61 .leaf .leaf)) (.node 109 (.node 93 .leaf .leaf) (.node 125 .leaf .leaf))) (.node 221 (.node 189 (.node 173 (.node 157 .leaf .leaf) .leaf) (.node 205 .leaf .leaf)) (.node 253 (.node 237 .leaf .leaf) (.node 269 .leaf .leaf)))) (.node 429 (.node 365 (.node 333 (.node 317 (.node 301 .leaf .leaf) .leaf) (.node 349 .leaf .leaf)) (.node 397 (.node 381 .leaf .leaf) (.node 413 .leaf .leaf))) (.node 509 (.node 477 (.node 461 (.node 445 .leaf .leaf) .leaf) (.node 493 .leaf .leaf)) (.node 541 (.node 525 .leaf .leaf) (.node 557 .leaf .leaf))))) (.node 861 (.node 717 (.node 653 (.node 621 (.node 605 (.node 589 .leaf .leaf) .leaf) (.node 637 .leaf .leaf)) (.node 685 (.node 669 .leaf .leaf) (.node 701 .leaf .leaf))) (.node 797 (.node 765 (.node 749 (.node 733 .leaf .leaf) .leaf) (.node 781 .leaf .leaf)) (.node 829 (.node 813 .leaf .leaf) (.node 845 .leaf .leaf)))) (.node 1005 (.node 941 (.node 909 (.node 893 (.node 877 .leaf .leaf) .leaf) (.node 925 .leaf .leaf)) (.node 973 (.node 957 .leaf .leaf) (.node 989 .leaf .leaf))) (.node 1069 (.node 1037 (.node 1021 .leaf .leaf) (.node 1053 .leaf .leaf)) (.node 1101 (.node 1085 .leaf .leaf) (.node 1117 .leaf .leaf)))))) (.node 1693 (.node 1421 (.node 1277 (.node 1213 (.node 1181 (.node 1165 (.node 1149 .leaf .leaf) .leaf) (.node 1197 .leaf .leaf)) (.node 1245 (.node 1229 .leaf .leaf) (.node 1261 .leaf .leaf))) (.node 1357 (.node 1325 (.node 1309 (.node 1293 .leaf .leaf) .leaf) (.node 1341 .leaf .leaf)) (.node 1389 (.node 1373 .leaf .leaf) (.node 1405 .leaf .leaf)))) (.node 1565 (.node 1501 (.node 1469 (.node 1453 (.node 1437 .leaf .leaf) .leaf) (.node 1485 .leaf .leaf)) (.node 1533 (.node 1517 .leaf .leaf) (.node 1549 .leaf .leaf))) (.node 1629 (.node 1597 (.node 1581 .leaf .leaf) (.node 1613 .leaf .leaf)) (.node 1661 (.node 1645 .leaf .leaf) (.node 1677 .leaf .leaf))))) (.node 1981 (.node 1837 (.node 1773 (.node 1741 (.node 1725 (.node 1709 .leaf .leaf) .leaf) (.node 1757 .leaf .leaf)) (.node 1805 (.node 1789 .leaf .leaf) (.node 1821 .leaf .leaf))) (.node 1917 (.node 1885 (.node 1869 (.node 1853 .leaf .leaf) .leaf) (.node 1901 .leaf .leaf)) (.node 1949 (.node 1933 .leaf .leaf) (.node 1965 .leaf .leaf)))) (.node 2125 (.node 2061 (.node 2029 (.node 2013 (.node 1997 .leaf .leaf) .leaf) (.node 2045 .leaf .leaf)) (.node 2093 (.node 2077 .leaf .leaf) (.node 2109 .leaf .leaf))) (.node 2189 (.node 2157 (.node 2141 .leaf .leaf) (.node 2173 .leaf .leaf)) (.node 3773 (.node 2205 .leaf .leaf) (.node 9261 .leaf .leaf))))))) (.node 8505 (.node 585 (.node 233 (.node 89 (.node 57 (.node 25 .leaf .leaf) (.node 73 .leaf .leaf)) (.node 201 (.node 105 .leaf .leaf) (.node 217 .leaf .leaf))) (.node 393 (.node 329 (.node 265 .leaf .leaf) (.node 345 .leaf .leaf)) (.node 441 (.node 425 .leaf .leaf) (.node 505 .leaf .leaf)))) (.node 1305 (.node 985 (.node 745 (.node 665 .leaf .leaf) (.node 825 .leaf .leaf)) (.node 1145 (.node 1065 .leaf .leaf) (.node 1225 .leaf .leaf))) (.node 2905 (.node 2025 (.node 1785 .leaf .leaf) (.node 2345 .leaf .leaf)) (.node 8505 (.node 3465 .leaf .leaf) .leaf)))) (.node 7875 (.node 323 (.node 179 (.node 99 (.node 67 (.node 35 (.node 19 .leaf .leaf) .leaf) (.node 83 .leaf .leaf)) (.node 147 (.node 131 (.node 115 .leaf .leaf) .leaf) (.node 163 .leaf .leaf))) (.node 259 (.node 227 (.node 211 (.node 195 .leaf .leaf) .leaf) (.node 243 .leaf .leaf)) (.node 291 (.node 275 .leaf .leaf) (.node 307 .leaf .leaf)))) (.node 899 (.node 595 (.node 435 (.node 371 (.node 339 .leaf .leaf) .leaf) (.node 483 .leaf .leaf)) (.node 819 (.node 707 .leaf .leaf) (.node 883 .leaf .leaf))) (.node 1155 (.node 1011 (.node 931 (.node 915 .leaf .leaf) .leaf) (.node 1043 .leaf .leaf)) (.node 1875 (.node 1827 .leaf .leaf) (.node 7875 .leaf .leaf))))) (.node 7803 (.node 891 (.node 123 (.node 107 .leaf .leaf) (.node 875 .leaf .leaf)) (.node 7803 (.node 3179 .leaf .leaf) .leaf)) .leaf .leaf) (.node 8085 (.node 1045 (.node 245 (.node 133 .leaf .leaf) (.node 1029 .leaf .leaf)) (.node 8085 (.node 1925 .leaf .leaf) .leaf)) .leaf .leaf)) (.node 9075 (.node 1075 (.node 435 (.node 147 (.node 115 .leaf .leaf) .leaf) (.node 1011 .leaf .leaf)) (.node 1331 (.node 1155 .leaf .leaf) (.node 9075 .leaf .leaf))) (.node 8775 (.node 999 (.node 231 (.node 199 (.node 183 .leaf .leaf) (.node 215 .leaf .leaf)) (.node 775 (.node 375 .leaf .leaf) (.node 983 .leaf .leaf))) (.node 1575 (.node 1175 (.node 1079 .leaf .leaf) (.node 1287 .leaf .leaf)) (.node 8775 (.node 3575 .leaf .leaf) .leaf))) .leaf .leaf) .leaf)) (.node 9477 (.node 949 (.node 469 (.node 229 (.node 117 (.node 53 (.node 21 (.node 5 .leaf .leaf) (.node 37 .leaf .leaf)) (.node 85 (.node 69 .leaf .leaf) (.node 101 .leaf .leaf))) (.node 181 (.node 149 (.node 133 .leaf .leaf) (.node 165 .leaf .leaf)) (.node 213 (.node 197 .leaf .leaf) .leaf))) (.node 357 (.node 293 (.node 261 (.node 245 .leaf .leaf) (.node 277 .leaf .leaf)) (.node 325 (.node 309 .leaf .leaf) (.node 341 .leaf .leaf))) (.node 421 (.node 389 (.node 373 .leaf .leaf) (.node 405 .leaf .leaf)) (.node 453 (.node 437 .leaf .leaf) .leaf)))) (.node 709 (.node 597 (.node 533 (.node 501 (.node 485 .leaf .leaf) (.node 517 .leaf .leaf)) (.node 565 (.node 549 .leaf .leaf) (.node 581 .leaf .leaf))) (.node 661 (.node 629 (.node 613 .leaf .leaf) (.node 645 .leaf .leaf)) (.node 693 (.node 677 .leaf .leaf) .leaf))) (.node 837 (.node 773 (.node 741 (.node 725 .leaf .leaf) (.node 757 .leaf .leaf)) (.node 805 (.node 789 .leaf .leaf) (.node 821 .leaf .leaf))) (.node 901 (.node 869 (.node 853 .leaf .leaf) (.node 885 .leaf .leaf)) (.node 933 (.node 917 .leaf .leaf) .leaf))))) (.node 1429 (.node 1189 (.node 1077 (.node 1013 (.node 981 (.node 965 .leaf .leaf) (.node 997 .leaf .leaf)) (.node 1045 (.node 1029 .leaf .leaf) (.node 1061 .leaf .leaf))) (.node 1141 (.node 1109 (.node 1093 .leaf .leaf) (.node 1125 .leaf .leaf)) (.node 1173 (.node 1157 .leaf .leaf) .leaf))) (.node 1317 (.node 1253 (.node 1221 (.node 1205 .leaf .leaf) (.node 1237 .leaf .leaf)) (.node 1285 (.node 1269 .leaf .leaf) (.node 1301 .leaf .leaf))) (.node 1381 (.node 1349 (.node 1333 .leaf .leaf) (.node 1365 .leaf .leaf)) (.node 1413 (.node 1397 .leaf .leaf) .leaf)))) (.node 1669 (.node 1557 (.node 1493 (.node 1461 (.node 1445 .leaf .leaf) (.node 1477 .leaf .leaf)) (.node 1525 (.node 1509 .leaf .leaf) (.node 1541 .leaf .leaf))) (.node 1621 (.node 1589 (.node 1573 .leaf .leaf) (.node 1605 .leaf .leaf)) (.node 1653 (.node 1637 .leaf .leaf) .leaf))) (.node 2821 (.node 1989 (.node 1701 (.node 1685 .leaf .leaf) (.node 1781 .leaf .leaf)) (.node 2405 (.node 2197 .leaf .leaf) (.node 2613 .leaf .leaf))) (.node 3653 (.node 3237 (.node 3029 .leaf .leaf) (.node 3445 .leaf .leaf)) (.node 9477 (.node 3861 .leaf .leaf) .leaf)))))) (.node 9405 (.node 1053 (.node 189 (.node 173 (.node 77 .leaf .leaf) .leaf) (.node 605 .leaf .leaf)) (.node 1485 (.node 1197 .leaf .leaf) (.node 9405 .leaf .leaf))) (.node 9375 (.node 847 (.node 431 (.node 223 (.node 111 (.node 63 (.node 31 (.node 15 .leaf .leaf) (.node 47 .leaf .leaf)) (.node 95 (.node 79 .leaf .leaf) .leaf)) (.node 175 (.node 143 (.node 127 .leaf .leaf) (.node 159 .leaf .leaf)) (.node 207 (.node 191 .leaf .leaf) .leaf))) (.node 335 (.node 287 (.node 255 (.node 239 .leaf .leaf) (.node 271 .leaf .leaf)) (.node 319 (.node 303 .leaf .leaf) .leaf)) (.node 383 (.node 367 (.node 351 .leaf .leaf) .leaf) (.node 415 (.node 399 .leaf .leaf) .leaf)))) (.node 639 (.node 543 (.node 495 (.node 463 (.node 447 .leaf .leaf) (.node 479 .leaf .leaf)) (.node 527 (.node 511 .leaf .leaf) .leaf)) (.node 591 (.node 575 (.node 559 .leaf .leaf) .leaf) (.node 623 (.node 607 .leaf .leaf) .leaf))) (.node 751 (.node 703 (.node 671 (.node 655 .leaf .leaf) (.node 687 .leaf .leaf)) (.node 735 (.node 719 .leaf .leaf) .leaf)) (.node 799 (.node 783 (.node 767 .leaf .leaf) .leaf) (.node 831 (.node 815 .leaf .leaf) .leaf))))) (.node 1263 (.node 1055 (.node 959 (.node 911 (.node 879 (.node 863 .leaf .leaf) (.node 895 .leaf .leaf)) (.node 943 (.node 927 .leaf .leaf) .leaf)) (.node 1007 (.node 991 (.node 975 .leaf .leaf) .leaf) (.node 1039 (.node 1023 .leaf .leaf) .leaf))) (.node 1167 (.node 1119 (.node 1087 (.node 1071 .leaf .leaf) (.node 1103 .leaf .leaf)) (.node 1151 (.node 1135 .leaf .leaf) .leaf)) (.node 1215 (.node 1199 (.node 1183 .leaf .leaf) .leaf) (.node 1247 (.node 1231 .leaf .leaf) .leaf)))) (.node 1647 (.node 1375 (.node 1327 (.node 1295 (.node 1279 .leaf .leaf) (.node 1311 .leaf .leaf)) (.node 1359 (.node 1343 .leaf .leaf) .leaf)) (.node 1503 (.node 1455 (.node 1407 .leaf .leaf) .leaf) (.node 1599 (.node 1551 .leaf .leaf) .leaf))) (.node 1983 (.node 1839 (.node 1743 (.node 1695 .leaf .leaf) (.node 1791 .leaf .leaf)) (.node 1935 (.node 1887 .leaf .leaf) .leaf)) (.node 2127 (.node 2079 (.node 2031 .leaf .leaf) .leaf) (.node 9375 (.node 2175 .leaf .leaf) .leaf)))))) .leaf .leaf) .leaf) (.node 9747 (.node 243 (.node 131 (.node 83 (.node 51 (.node 35 .leaf .leaf) .leaf) (.node 99 .leaf .leaf)) (.node 195 (.node 179 (.node 147 .leaf .leaf) .leaf) (.node 227 .leaf .leaf))) (.node 1235 (.node 1091 (.node 627 (.node 323 .leaf .leaf) .leaf) (.node 1107 .leaf .leaf)) (.node 3971 (.node 1539 .leaf .leaf) (.node 9747 .leaf .leaf)))) (.node 9633 (.node 1521 (.node 1105 (.node 1073 .leaf .leaf) (.node 1121 .leaf .leaf)) (.node 9633 (.node 1729 .leaf .leaf) .leaf)) .leaf .leaf) .leaf))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def vtRRRR : VTree := (.node 15625 (.node 1833 (.node 921 (.node 457 (.node 233 (.node 121 (.node 57 (.node 25 (.node 9 .leaf .leaf) (.node 41 .leaf .leaf)) (.node 89 (.node 73 .leaf .leaf) (.node 105 .leaf .leaf))) (.node 185 (.node 153 (.node 137 .leaf .leaf) (.node 169 .leaf .leaf)) (.node 217 (.node 201 .leaf .leaf) .leaf))) (.node 345 (.node 297 (.node 265 (.node 249 .leaf .leaf) (.node 281 .leaf .leaf)) (.node 329 (.node 313 .leaf .leaf) .leaf)) (.node 409 (.node 377 (.node 361 .leaf .leaf) (.node 393 .leaf .leaf)) (.node 441 (.node 425 .leaf .leaf) .leaf)))) (.node 697 (.node 585 (.node 521 (.node 489 (.node 473 .leaf .leaf) (.node 505 .leaf .leaf)) (.node 553 (.node 537 .leaf .leaf) (.node 569 .leaf .leaf))) (.node 649 (.node 617 (.node 601 .leaf .leaf) (.node 633 .leaf .leaf)) (.node 681 (.node 665 .leaf .leaf) .leaf))) (.node 809 (.node 761 (.node 729 (.node 713 .leaf .leaf) (.node 745 .leaf .leaf)) (.node 793 (.node 777 .leaf .leaf) .leaf)) (.node 873 (.node 841 (.node 825 .leaf .leaf) (.node 857 .leaf .leaf)) (.node 905 (.node 889 .leaf .leaf) .leaf))))) (.node 1385 (.node 1161 (.node 1049 (.node 985 (.node 953 (.node 937 .leaf .leaf) (.node 969 .leaf .leaf)) (.node 1017 (.node 1001 .leaf .leaf) (.node 1033 .leaf .leaf))) (.node 1113 (.node 1081 (.node 1065 .leaf .leaf) (.node 1097 .leaf .leaf)) (.node 1145 (.node 1129 .leaf .leaf) .leaf))) (.node 1273 (.node 1225 (.node 1193 (.node 1177 .leaf .leaf) (.node 1209 .leaf .leaf)) (.node 1257 (.node 1241 .leaf .leaf) .leaf)) (.node 1337 (.node 1305 (.node 1289 .leaf .leaf) (.node 1321 .leaf .leaf)) (.node 1369 (.node 1353 .leaf .leaf) .leaf)))) (.node 1609 (.node 1497 (.node 1449 (.node 1417 (.node 1401 .leaf .leaf) (.node 1433 .leaf .leaf)) (.node 1481 (.node 1465 .leaf .leaf) .leaf)) (.node 1561 (.node 1529 (.node 1513 .leaf .leaf) (.node 1545 .leaf .leaf)) (.node 1593 (.node 1577 .leaf .leaf) .leaf))) (.node 1721 (.node 1673 (.node 1641 (.node 1625 .leaf .leaf) (.node 1657 .leaf .leaf)) (.node 1705 (.node 1689 .leaf .leaf) .leaf)) (.node 1785 (.node 1753 (.node 1737 .leaf .leaf) (.node 1769 .leaf .leaf)) (.node 1817 (.node 1801 .leaf .leaf) .leaf)))))) (.node 2745 (.node 2297 (.node 2073 (.node 1961 (.node 1897 (.node 1865 (.node 1849 .leaf .leaf) (.node 1881 .leaf .leaf)) (.node 1929 (.node 1913 .leaf .leaf) (.node 1945 .leaf .leaf))) (.node 2025 (.node 1993 (.node 1977 .leaf .leaf) (.node 2009 .leaf .leaf)) (.node 2057 (.node 2041 .leaf .leaf) .leaf))) (.node 2185 (.node 2137 (.node 2105 (.node 2089 .leaf .leaf) (.node 2121 .leaf .leaf)) (.node 2169 (.node 2153 .leaf .leaf) .leaf)) (.node 2249 (.node 2217 (.node 2201 .leaf .leaf) (.node 2233 .leaf .leaf)) (.node 2281 (.node 2265 .leaf .leaf) .leaf)))) (.node 2521 (.node 2409 (.node 2361 (.node 2329 (.node 2313 .leaf .leaf) (.node 2345 .leaf .leaf)) (.node 2393 (.node 2377 .leaf .leaf) .leaf)) (.node 2473 (.node 2441 (.node 2425 .leaf .leaf) (.node 2457 .leaf .leaf)) (.node 2505 (.node 2489 .leaf .leaf) .leaf))) (.node 2633 (.node 2585 (.node 2553 (.node 2537 .leaf .leaf) (.node 2569 .leaf .leaf)) (.node 2617 (.node 2601 .leaf .leaf) .leaf)) (.node 2697 (.node 2665 (.node 2649 .leaf .leaf) (.node 2681 .leaf .leaf)) (.node 2729 (.node 2713 .leaf .leaf) .leaf))))) (.node 3209 (.node 2985 (.node 2873 (.node 2809 (.node 2777 (.node 2761 .leaf .leaf) (.node 2793 .leaf .leaf)) (.node 2841 (.node 2825 .leaf .leaf) (.node 2857 .leaf .leaf))) (.node 2937 (.node 2905 (.node 2889 .leaf .leaf) (.node 2921 .leaf .leaf)) (.node 2969 (.node 2953 .leaf .leaf) .leaf))) (.node 3097 (.node 3049 (.node 3017 (.node 3001 .leaf .leaf) (.node 3033 .leaf .leaf)) (.node 3081 (.node 3065 .leaf .leaf) .leaf)) (.node 3161 (.node 3129 (.node 3113 .leaf .leaf) (.node 3145 .leaf .leaf)) (.node 3193 (.node 3177 .leaf .leaf) .leaf)))) (.node 3433 (.node 3321 (.node 3273 (.node 3241 (.node 3225 .leaf .leaf) (.node 3257 .leaf .leaf)) (.node 3305 (.node 3289 .leaf .leaf) .leaf)) (.node 3385 (.node 3353 (.node 3337 .leaf .leaf) (.node 3369 .leaf .leaf)) (.node 3417 (.node 3401 .leaf .leaf) .leaf))) (.node 3545 (.node 3497 (.node 3465 (.node 3449 .leaf .leaf) (.node 3481 .leaf .leaf)) (.node 3529 (.node 3513 .leaf .leaf) .leaf)) (.node 3609 (.node 3577 (.node 3561 .leaf .leaf) (.node 3593 .leaf .leaf)) (.node 15625 (.node 3625 .leaf .leaf) .leaf))))))) (.node 14157 (.node 1677 (.node 1581 (.node 301 .leaf .leaf) .leaf) (.node 14157 (.node 2541 .leaf .leaf) .leaf)) (.node 12555 (.node 635 (.node 219 (.node 139 (.node 107 (.node 11 .leaf .leaf) .leaf) (.node 187 (.node 155 .leaf .leaf) .leaf)) (.node 507 (.node 459 (.node 363 .leaf .leaf) .leaf) (.node 571 .leaf .leaf))) (.node 1515 (.node 891 (.node 715 (.node 651 .leaf .leaf) .leaf) (.node 1435 .leaf .leaf)) (.node 5115 (.node 2635 (.node 1755 .leaf .leaf) .leaf) (.node 12555 .leaf .leaf)))) (.node 11913 (.node 1881 (.node 1353 .leaf .leaf) (.node 11913 .leaf .leaf)) (.node 11583 (.node 1375 (.node 671 (.node 319 (.node 143 .leaf .leaf) (.node 495 .leaf .leaf)) (.node 1023 (.node 847 .leaf .leaf) (.node 1199 .leaf .leaf))) (.node 2079 (.node 1727 (.node 1551 .leaf .leaf) (.node 1903 .leaf .leaf)) (.node 4719 (.node 2431 .leaf .leaf) (.node 11583 .leaf .leaf)))) .leaf .leaf) (.node 11979 (.node 731 (.node 363 (.node 187 (.node 91 (.node 43 (.node 27 (.node 11 .leaf .leaf) .leaf) (.node 75 (.node 59 .leaf .leaf) .leaf)) (.node 139 (.node 123 (.node 107 .leaf .leaf) .leaf) (.node 171 (.node 155 .leaf .leaf) .leaf))) (.node 283 (.node 235 (.node 219 (.node 203 .leaf .leaf) .leaf) (.node 267 (.node 251 .leaf .leaf) .leaf)) (.node 331 (.node 315 (.node 299 .leaf .leaf) .leaf) (.node 347 .leaf .leaf)))) (.node 555 (.node 459 (.node 411 (.node 395 (.node 379 .leaf .leaf) .leaf) (.node 443 (.node 427 .leaf .leaf) .leaf)) (.node 507 (.node 491 (.node 475 .leaf .leaf) .leaf) (.node 539 (.node 523 .leaf .leaf) .leaf))) (.node 651 (.node 603 (.node 587 (.node 571 .leaf .leaf) .leaf) (.node 635 (.node 619 .leaf .leaf) .leaf)) (.node 699 (.node 683 (.node 667 .leaf .leaf) .leaf) (.node 715 .leaf .leaf))))) (.node 1099 (.node 923 (.node 827 (.node 779 (.node 763 (.node 747 .leaf .leaf) .leaf) (.node 811 (.node 795 .leaf .leaf) .leaf)) (.node 875 (.node 859 (.node 843 .leaf .leaf) .leaf) (.node 907 (.node 891 .leaf .leaf) .leaf))) (.node 1019 (.node 971 (.node 955 (.node 939 .leaf .leaf) .leaf) (.node 1003 (.node 987 .leaf .leaf) .leaf)) (.node 1067 (.node 1051 (.node 1035 .leaf .leaf) .leaf) (.node 1083 .leaf .leaf)))) (.node 1275 (.node 1195 (.node 1147 (.node 1131 (.node 1115 .leaf .leaf) .leaf) (.node 1179 (.node 1163 .leaf .leaf) .leaf)) (.node 1243 (.node 1227 (.node 1211 .leaf .leaf) .leaf) (.node 1259 .leaf .leaf))) (.node 1371 (.node 1323 (.node 1307 (.node 1291 .leaf .leaf) .leaf) (.node 1355 (.node 1339 .leaf .leaf) .leaf)) (.node 1419 (.node 1403 (.node 1387 .leaf .leaf) .leaf) (.node 11979 .leaf .leaf)))))) .leaf .leaf)) (.node 12825 (.node 1433 (.node 281 (.node 233 (.node 121 (.node 105 .leaf .leaf) .leaf) (.node 249 .leaf .leaf)) (.node 425 (.node 297 .leaf .leaf) (.node 825 .leaf .leaf))) (.node 1881 (.node 1577 (.node 1449 .leaf .leaf) (.node 1625 .leaf .leaf)) (.node 5225 (.node 2025 .leaf .leaf) (.node 12825 .leaf .leaf)))) (.node 12753 (.node 1521 (.node 273 (.node 177 .leaf .leaf) (.node 1425 .leaf .leaf)) (.node 12753 (.node 2289 .leaf .leaf) .leaf)) .leaf .leaf) .leaf)) (.node 14739 (.node 851 (.node 419 (.node 211 (.node 99 (.node 51 (.node 19 (.node 3 .leaf .leaf) (.node 35 .leaf .leaf)) (.node 83 (.node 67 .leaf .leaf) .leaf)) (.node 163 (.node 131 (.node 115 .leaf .leaf) (.node 147 .leaf .leaf)) (.node 195 (.node 179 .leaf .leaf) .leaf))) (.node 323 (.node 275 (.node 243 (.node 227 .leaf .leaf) (.node 259 .leaf .leaf)) (.node 307 (.node 291 .leaf .leaf) .leaf)) (.node 371 (.node 355 (.node 339 .leaf .leaf) .leaf) (.node 403 (.node 387 .leaf .leaf) .leaf)))) (.node 643 (.node 531 (.node 483 (.node 451 (.node 435 .leaf .leaf) (.node 467 .leaf .leaf)) (.node 515 (.node 499 .leaf .leaf) .leaf)) (.node 595 (.node 563 (.node 547 .leaf .leaf) (.node 579 .leaf .leaf)) (.node 627 (.node 611 .leaf .leaf) .leaf))) (.node 755 (.node 707 (.node 675 (.node 659 .leaf .leaf) (.node 691 .leaf .leaf)) (.node 739 (.node 723 .leaf .leaf) .leaf)) (.node 803 (.node 787 (.node 771 .leaf .leaf) .leaf) (.node 835 (.node 819 .leaf .leaf) .leaf))))) (.node 1283 (.node 1075 (.node 963 (.node 915 (.node 883 (.node 867 .leaf .leaf) (.node 899 .leaf .leaf)) (.node 947 (.node 931 .leaf .leaf) .leaf)) (.node 1027 (.node 995 (.node 979 .leaf .leaf) (.node 1011 .leaf .leaf)) (.node 1059 (.node 1043 .leaf .leaf) .leaf))) (.node 1187 (.node 1139 (.node 1107 (.node 1091 .leaf .leaf) (.node 1123 .leaf .leaf)) (.node 1171 (.node 1155 .leaf .leaf) .leaf)) (.node 1235 (.node 1219 (.node 1203 .leaf .leaf) .leaf) (.node 1267 (.node 1251 .leaf .leaf) .leaf)))) (.node 1507 (.node 1395 (.node 1347 (.node 1315 (.node 1299 .leaf .leaf) (.node 1331 .leaf .leaf)) (.node 1379 (.node 1363 .leaf .leaf) .leaf)) (.node 1459 (.node 1427 (.node 1411 .leaf .leaf) (.node 1443 .leaf .leaf)) (.node 1491 (.node 1475 .leaf .leaf) .leaf))) (.node 1619 (.node 1571 (.node 1539 (.node 1523 .leaf .leaf) (.node 1555 .leaf .leaf)) (.node 1603 (.node 1587 .leaf .leaf) .leaf)) (.node 1667 (.node 1651 (.node 1635 .leaf .leaf) .leaf) (.node 14739 (.node 1683 .leaf .leaf) .leaf)))))) (.node 14625 (.node 417 (.node 241 (.node 145 (.node 65 (.node 49 (.node 33 .leaf .leaf) .leaf) (.node 129 (.node 113 .leaf .leaf) .leaf)) (.node 193 (.node 177 (.node 161 .leaf .leaf) .leaf) (.node 225 (.node 209 .leaf .leaf) .leaf))) (.node 337 (.node 289 (.node 273 (.node 257 .leaf .leaf) .leaf) (.node 321 (.node 305 .leaf .leaf) .leaf)) (.node 385 (.node 369 (.node 353 .leaf .leaf) .leaf) (.node 401 .leaf .leaf)))) (.node 1521 (.node 513 (.node 465 (.node 449 (.node 433 .leaf .leaf) .leaf) (.node 497 (.node 481 .leaf .leaf) .leaf)) (.node 897 (.node 689 (.node 609 .leaf .leaf) .leaf) (.node 1313 (.node 1105 .leaf .leaf) .leaf))) (.node 1937 (.node 1665 (.node 1649 (.node 1633 .leaf .leaf) .leaf) (.node 1761 (.node 1729 .leaf .leaf) .leaf)) (.node 3393 (.node 2625 (.node 2145 .leaf .leaf) .leaf) (.node 14625 .leaf .leaf))))) (.node 14175 (.node 751 (.node 399 (.node 287 (.node 223 (.node 175 (.node 63 .leaf .leaf) (.node 207 .leaf .leaf)) (.node 255 (.node 239 .leaf .leaf) (.node 271 .leaf .leaf))) (.node 351 (.node 319 (.node 303 .leaf .leaf) (.node 335 .leaf .leaf)) (.node 383 (.node 367 .leaf .leaf) .leaf))) (.node 623 (.node 463 (.node 431 (.node 415 .leaf .leaf) (.node 447 .leaf .leaf)) (.node 495 (.node 479 .leaf .leaf) (.node 511 .leaf .leaf))) (.node 703 (.node 671 (.node 655 .leaf .leaf) (.node 687 .leaf .leaf)) (.node 735 (.node 719 .leaf .leaf) .leaf)))) (.node 1583 (.node 975 (.node 815 (.node 783 (.node 767 .leaf .leaf) (.node 799 .leaf .leaf)) (.node 847 (.node 831 .leaf .leaf) (.node 959 .leaf .leaf))) (.node 1375 (.node 1183 (.node 1071 .leaf .leaf) (.node 1295 .leaf .leaf)) (.node 1519 (.node 1407 .leaf .leaf) .leaf))) (.node 1967 (.node 1647 (.node 1615 (.node 1599 .leaf .leaf) (.node 1631 .leaf .leaf)) (.node 1775 (.node 1743 .leaf .leaf) (.node 1855 .leaf .leaf))) (.node 3375 (.node 2175 (.node 2079 .leaf .leaf) (.node 2975 .leaf .leaf)) (.node 14175 (.node 5775 .leaf .leaf) .leaf))))) .leaf .leaf) .leaf) (.node 15309 (.node 2029 (.node 1021 (.node 509 (.node 253 (.node 125 (.node 61 (.node 29 (.node 13 .leaf .leaf) (.node 45 .leaf .leaf)) (.node 93 (.node 77 .leaf .leaf) (.node 109 .leaf .leaf))) (.node 189 (.node 157 (.node 141 .leaf .leaf) (.node 173 .leaf .leaf)) (.node 221 (.node 205 .leaf .leaf) (.node 237 .leaf .leaf)))) (.node 381 (.node 317 (.node 285 (.node 269 .leaf .leaf) (.node 301 .leaf .leaf)) (.node 349 (.node 333 .leaf .leaf) (.node 365 .leaf .leaf))) (.node 445 (.node 413 (.node 397 .leaf .leaf) (.node 429 .leaf .leaf)) (.node 477 (.node 461 .leaf .leaf) (.node 493 .leaf .leaf))))) (.node 765 (.node 637 (.node 573 (.node 541 (.node 525 .leaf .leaf) (.node 557 .leaf .leaf)) (.node 605 (.node 589 .leaf .leaf) (.node 621 .leaf .leaf))) (.node 701 (.node 669 (.node 653 .leaf .leaf) (.node 685 .leaf .leaf)) (.node 733 (.node 717 .leaf .leaf) (.node 749 .leaf .leaf)))) (.node 893 (.node 829 (.node 797 (.node 781 .leaf .leaf) (.node 813 .leaf .leaf)) (.node 861 (.node 845 .leaf .leaf) (.node 877 .leaf .leaf))) (.node 957 (.node 925 (.node 909 .leaf .leaf) (.node 941 .leaf .leaf)) (.node 989 (.node 973 .leaf .leaf) (.node 1005 .leaf .leaf)))))) (.node 1533 (.node 1277 (.node 1149 (.node 1085 (.node 1053 (.node 1037 .leaf .leaf) (.node 1069 .leaf .leaf)) (.node 1117 (.node 1101 .leaf .leaf) (.node 1133 .leaf .leaf))) (.node 1213 (.node 1181 (.node 1165 .leaf .leaf) (.node 1197 .leaf .leaf)) (.node 1245 (.node 1229 .leaf .leaf) (.node 1261 .leaf .leaf)))) (.node 1405 (.node 1341 (.node 1309 (.node 1293 .leaf .leaf) (.node 1325 .leaf .leaf)) (.node 1373 (.node 1357 .leaf .leaf) (.node 1389 .leaf .leaf))) (.node 1469 (.node 1437 (.node 1421 .leaf .leaf) (.node 1453 .leaf .leaf)) (.node 1501 (.node 1485 .leaf .leaf) (.node 1517 .leaf .leaf))))) (.node 1789 (.node 1661 (.node 1597 (.node 1565 (.node 1549 .leaf .leaf) (.node 1581 .leaf .leaf)) (.node 1629 (.node 1613 .leaf .leaf) (.node 1645 .leaf .leaf))) (.node 1725 (.node 1693 (.node 1677 .leaf .leaf) (.node 1709 .leaf .leaf)) (.node 1757 (.node 1741 .leaf .leaf) (.node 1773 .leaf .leaf)))) (.node 1917 (.node 1853 (.node 1821 (.node 1805 .leaf .leaf) (.node 1837 .leaf .leaf)) (.node 1885 (.node 1869 .leaf .leaf) (.node 1901 .leaf .leaf))) (.node 1981 (.node 1949 (.node 1933 .leaf .leaf) (.node 1965 .leaf .leaf)) (.node 2013 (.node 1997 .leaf .leaf) .leaf)))))) (.node 3053 (.node 2541 (.node 2285 (.node 2157 (.node 2093 (.node 2061 (.node 2045 .leaf .leaf) (.node 2077 .leaf .leaf)) (.node 2125 (.node 2109 .leaf .leaf) (.node 2141 .leaf .leaf))) (.node 2221 (.node 2189 (.node 2173 .leaf .leaf) (.node 2205 .leaf .leaf)) (.node 2253 (.node 2237 .leaf .leaf) (.node 2269 .leaf .leaf)))) (.node 2413 (.node 2349 (.node 2317 (.node 2301 .leaf .leaf) (.node 2333 .leaf .leaf)) (.node 2381 (.node 2365 .leaf .leaf) (.node 2397 .leaf .leaf))) (.node 2477 (.node 2445 (.node 2429 .leaf .leaf) (.node 2461 .leaf .leaf)) (.node 2509 (.node 2493 .leaf .leaf) (.node 2525 .leaf .leaf))))) (.node 2797 (.node 2669 (.node 2605 (.node 2573 (.node 2557 .leaf .leaf) (.node 2589 .leaf .leaf)) (.node 2637 (.node 2621 .leaf .leaf) (.node 2653 .leaf .leaf))) (.node 2733 (.node 2701 (.node 2685 .leaf .leaf) (.node 2717 .leaf .leaf)) (.node 2765 (.node 2749 .leaf .leaf) (.node 2781 .leaf .leaf)))) (.node 2925 (.node 2861 (.node 2829 (.node 2813 .leaf .leaf) (.node 2845 .leaf .leaf)) (.node 2893 (.node 2877 .leaf .leaf) (.node 2909 .leaf .leaf))) (.node 2989 (.node 2957 (.node 2941 .leaf .leaf) (.node 2973 .leaf .leaf)) (.node 3021 (.node 3005 .leaf .leaf) (.node 3037 .leaf .leaf)))))) (.node 3565 (.node 3309 (.node 3181 (.node 3117 (.node 3085 (.node 3069 .leaf .leaf) (.node 3101 .leaf .leaf)) (.node 3149 (.node 3133 .leaf .leaf) (.node 3165 .leaf .leaf))) (.node 3245 (.node 3213 (.node 3197 .leaf .leaf) (.node 3229 .leaf .leaf)) (.node 3277 (.node 3261 .leaf .leaf) (.node 3293 .leaf .leaf)))) (.node 3437 (.node 3373 (.node 3341 (.node 3325 .leaf .leaf) (.node 3357 .leaf .leaf)) (.node 3405 (.node 3389 .leaf .leaf) (.node 3421 .leaf .leaf))) (.node 3501 (.node 3469 (.node 3453 .leaf .leaf) (.node 3485 .leaf .leaf)) (.node 3533 (.node 3517 .leaf .leaf) (.node 3549 .leaf .leaf))))) (.node 4781 (.node 3885 (.node 3629 (.node 3597 (.node 3581 .leaf .leaf) (.node 3613 .leaf .leaf)) (.node 3661 (.node 3645 .leaf .leaf) (.node 3773 .leaf .leaf))) (.node 4333 (.node 4109 (.node 3997 .leaf .leaf) (.node 4221 .leaf .leaf)) (.node 4557 (.node 4445 .leaf .leaf) (.node 4669 .leaf .leaf)))) (.node 5677 (.node 5229 (.node 5005 (.node 4893 .leaf .leaf) (.node 5117 .leaf .leaf)) (.node 5453 (.node 5341 .leaf .leaf) (.node 5565 .leaf .leaf))) (.node 6125 (.node 5901 (.node 5789 .leaf .leaf) (.node 6013 .leaf .leaf)) (.node 15309 (.node 6237 .leaf .leaf) .leaf))))))) (.node 15015 (.node 1815 (.node 455 (.node 343 (.node 231 .leaf .leaf) .leaf) (.node 1687 .leaf .leaf)) (.node 3575 (.node 2695 (.node 1911 .leaf .leaf) .leaf) (.node 15015 .leaf .leaf))) .leaf .leaf) .leaf))) (.node 25515 (.node 3115 (.node 1563 (.node 779 (.node 395 (.node 203 (.node 107 (.node 59 (.node 27 (.node 11 .leaf .leaf) (.node 43 .leaf .leaf)) (.node 91 (.node 75 .leaf .leaf) .leaf)) (.node 155 (.node 139 (.node 123 .leaf .leaf) .leaf) (.node 187 (.node 171 .leaf .leaf) .leaf))) (.node 299 (.node 251 (.node 235 (.node 219 .leaf .leaf) .leaf) (.node 283 (.node 267 .leaf .leaf) .leaf)) (.node 347 (.node 331 (.node 315 .leaf .leaf) .leaf) (.node 379 (.node 363 .leaf .leaf) .leaf)))) (.node 587 (.node 491 (.node 443 (.node 427 (.node 411 .leaf .leaf) .leaf) (.node 475 (.node 459 .leaf .leaf) .leaf)) (.node 539 (.node 523 (.node 507 .leaf .leaf) .leaf) (.node 571 (.node 555 .leaf .leaf) .leaf))) (.node 683 (.node 635 (.node 619 (.node 603 .leaf .leaf) .leaf) (.node 667 (.node 651 .leaf .leaf) .leaf)) (.node 731 (.node 715 (.node 699 .leaf .leaf) .leaf) (.node 763 (.node 747 .leaf .leaf) .leaf))))) (.node 1179 (.node 987 (.node 891 (.node 843 (.node 811 (.node 795 .leaf .leaf) (.node 827 .leaf .leaf)) (.node 875 (.node 859 .leaf .leaf) .leaf)) (.node 939 (.node 923 (.node 907 .leaf .leaf) .leaf) (.node 971 (.node 955 .leaf .leaf) .leaf))) (.node 1083 (.node 1035 (.node 1019 (.node 1003 .leaf .leaf) .leaf) (.node 1067 (.node 1051 .leaf .leaf) .leaf)) (.node 1131 (.node 1115 (.node 1099 .leaf .leaf) .leaf) (.node 1163 (.node 1147 .leaf .leaf) .leaf)))) (.node 1371 (.node 1275 (.node 1227 (.node 1211 (.node 1195 .leaf .leaf) .leaf) (.node 1259 (.node 1243 .leaf .leaf) .leaf)) (.node 1323 (.node 1307 (.node 1291 .leaf .leaf) .leaf) (.node 1355 (.node 1339 .leaf .leaf) .leaf))) (.node 1467 (.node 1419 (.node 1403 (.node 1387 .leaf .leaf) .leaf) (.node 1451 (.node 1435 .leaf .leaf) .leaf)) (.node 1515 (.node 1499 (.node 1483 .leaf .leaf) .leaf) (.node 1547 (.node 1531 .leaf .leaf) .leaf)))))) (.node 2347 (.node 1963 (.node 1771 (.node 1675 (.node 1627 (.node 1595 (.node 1579 .leaf .leaf) (.node 1611 .leaf .leaf)) (.node 1659 (.node 1643 .leaf .leaf) .leaf)) (.node 1723 (.node 1707 (.node 1691 .leaf .leaf) .leaf) (.node 1755 (.node 1739 .leaf .leaf) .leaf))) (.node 1867 (.node 1819 (.node 1803 (.node 1787 .leaf .leaf) .leaf) (.node 1851 (.node 1835 .leaf .leaf) .leaf)) (.node 1915 (.node 1899 (.node 1883 .leaf .leaf) .leaf) (.node 1947 (.node 1931 .leaf .leaf) .leaf)))) (.node 2155 (.node 2059 (.node 2011 (.node 1995 (.node 1979 .leaf .leaf) .leaf) (.node 2043 (.node 2027 .leaf .leaf) .leaf)) (.node 2107 (.node 2091 (.node 2075 .leaf .leaf) .leaf) (.node 2139 (.node 2123 .leaf .leaf) .leaf))) (.node 2251 (.node 2203 (.node 2187 (.node 2171 .leaf .leaf) .leaf) (.node 2235 (.node 2219 .leaf .leaf) .leaf)) (.node 2299 (.node 2283 (.node 2267 .leaf .leaf) .leaf) (.node 2331 (.node 2315 .leaf .leaf) .leaf))))) (.node 2731 (.node 2539 (.node 2443 (.node 2395 (.node 2379 (.node 2363 .leaf .leaf) .leaf) (.node 2427 (.node 2411 .leaf .leaf) .leaf)) (.node 2491 (.node 2475 (.node 2459 .leaf .leaf) .leaf) (.node 2523 (.node 2507 .leaf .leaf) .leaf))) (.node 2635 (.node 2587 (.node 2571 (.node 2555 .leaf .leaf) .leaf) (.node 2619 (.node 2603 .leaf .leaf) .leaf)) (.node 2683 (.node 2667 (.node 2651 .leaf .leaf) .leaf) (.node 2715 (.node 2699 .leaf .leaf) .leaf)))) (.node 2923 (.node 2827 (.node 2779 (.node 2763 (.node 2747 .leaf .leaf) .leaf) (.node 2811 (.node 2795 .leaf .leaf) .leaf)) (.node 2875 (.node 2859 (.node 2843 .leaf .leaf) .leaf) (.node 2907 (.node 2891 .leaf .leaf) .leaf))) (.node 3019 (.node 2971 (.node 2955 (.node 2939 .leaf .leaf) .leaf) (.node 3003 (.node 2987 .leaf .leaf) .leaf)) (.node 3067 (.node 3051 (.node 3035 .leaf .leaf) .leaf) (.node 3099 (.node 3083 .leaf .leaf) .leaf))))))) (.node 4683 (.node 3899 (.node 3515 (.node 3323 (.node 3227 (.node 3179 (.node 3147 (.node 3131 .leaf .leaf) (.node 3163 .leaf .leaf)) (.node 3211 (.node 3195 .leaf .leaf) .leaf)) (.node 3275 (.node 3259 (.node 3243 .leaf .leaf) .leaf) (.node 3307 (.node 3291 .leaf .leaf) .leaf))) (.node 3419 (.node 3371 (.node 3355 (.node 3339 .leaf .leaf) .leaf) (.node 3403 (.node 3387 .leaf .leaf) .leaf)) (.node 3467 (.node 3451 (.node 3435 .leaf .leaf) .leaf) (.node 3499 (.node 3483 .leaf .leaf) .leaf)))) (.node 3707 (.node 3611 (.node 3563 (.node 3547 (.node 3531 .leaf .leaf) .leaf) (.node 3595 (.node 3579 .leaf .leaf) .leaf)) (.node 3659 (.node 3643 (.node 3627 .leaf .leaf) .leaf) (.node 3691 (.node 3675 .leaf .leaf) .leaf))) (.node 3803 (.node 3755 (.node 3739 (.node 3723 .leaf .leaf) .leaf) (.node 3787 (.node 3771 .leaf .leaf) .leaf)) (.node 3851 (.node 3835 (.node 3819 .leaf .leaf) .leaf) (.node 3883 (.node 3867 .leaf .leaf) .leaf))))) (.node 4299 (.node 4107 (.node 4011 (.node 3963 (.node 3931 (.node 3915 .leaf .leaf) (.node 3947 .leaf .leaf)) (.node 3995 (.node 3979 .leaf .leaf) .leaf)) (.node 4059 (.node 4043 (.node 4027 .leaf .leaf) .leaf) (.node 4091 (.node 4075 .leaf .leaf) .leaf))) (.node 4203 (.node 4155 (.node 4139 (.node 4123 .leaf .leaf) .leaf) (.node 4187 (.node 4171 .leaf .leaf) .leaf)) (.node 4251 (.node 4235 (.node 4219 .leaf .leaf) .leaf) (.node 4283 (.node 4267 .leaf .leaf) .leaf)))) (.node 4491 (.node 4395 (.node 4347 (.node 4331 (.node 4315 .leaf .leaf) .leaf) (.node 4379 (.node 4363 .leaf .leaf) .leaf)) (.node 4443 (.node 4427 (.node 4411 .leaf .leaf) .leaf) (.node 4475 (.node 4459 .leaf .leaf) .leaf))) (.node 4587 (.node 4539 (.node 4523 (.node 4507 .leaf .leaf) .leaf) (.node 4571 (.node 4555 .leaf .leaf) .leaf)) (.node 4635 (.node 4619 (.node 4603 .leaf .leaf) .leaf) (.node 4667 (.node 4651 .leaf .leaf) .leaf)))))) (.node 5467 (.node 5083 (.node 4891 (.node 4795 (.node 4747 (.node 4715 (.node 4699 .leaf .leaf) (.node 4731 .leaf .leaf)) (.node 4779 (.node 4763 .leaf .leaf) .leaf)) (.node 4843 (.node 4827 (.node 4811 .leaf .leaf) .leaf) (.node 4875 (.node 4859 .leaf .leaf) .leaf))) (.node 4987 (.node 4939 (.node 4923 (.node 4907 .leaf .leaf) .leaf) (.node 4971 (.node 4955 .leaf .leaf) .leaf)) (.node 5035 (.node 5019 (.node 5003 .leaf .leaf) .leaf) (.node 5067 (.node 5051 .leaf .leaf) .leaf)))) (.node 5275 (.node 5179 (.node 5131 (.node 5115 (.node 5099 .leaf .leaf) .leaf) (.node 5163 (.node 5147 .leaf .leaf) .leaf)) (.node 5227 (.node 5211 (.node 5195 .leaf .leaf) .leaf) (.node 5259 (.node 5243 .leaf .leaf) .leaf))) (.node 5371 (.node 5323 (.node 5307 (.node 5291 .leaf .leaf) .leaf) (.node 5355 (.node 5339 .leaf .leaf) .leaf)) (.node 5419 (.node 5403 (.node 5387 .leaf .leaf) .leaf) (.node 5451 (.node 5435 .leaf .leaf) .leaf))))) (.node 5851 (.node 5659 (.node 5563 (.node 5515 (.node 5499 (.node 5483 .leaf .leaf) .leaf) (.node 5547 (.node 5531 .leaf .leaf) .leaf)) (.node 5611 (.node 5595 (.node 5579 .leaf .leaf) .leaf) (.node 5643 (.node 5627 .leaf .leaf) .leaf))) (.node 5755 (.node 5707 (.node 5691 (.node 5675 .leaf .leaf) .leaf) (.node 5739 (.node 5723 .leaf .leaf) .leaf)) (.node 5803 (.node 5787 (.node 5771 .leaf .leaf) .leaf) (.node 5835 (.node 5819 .leaf .leaf) .leaf)))) (.node 6043 (.node 5947 (.node 5899 (.node 5883 (.node 5867 .leaf .leaf) .leaf) (.node 5931 (.node 5915 .leaf .leaf) .leaf)) (.node 5995 (.node 5979 (.node 5963 .leaf .leaf) .leaf) (.node 6027 (.node 6011 .leaf .leaf) .leaf))) (.node 8155 (.node 6475 (.node 6075 (.node 6059 .leaf .leaf) .leaf) (.node 7595 (.node 7035 .leaf .leaf) .leaf)) (.node 9835 (.node 9275 (.node 8715 .leaf .leaf) .leaf) (.node 25515 (.node 10395 .leaf .leaf) .leaf)))))))) (.node 22275 (.node 979 (.node 403 (.node 259 (.node 99 (.node 51 (.node 35 .leaf .leaf) .leaf) (.node 211 (.node 147 .leaf .leaf) .leaf)) (.node 355 (.node 307 (.node 275 .leaf .leaf) .leaf) (.node 387 .leaf .leaf))) (.node 595 (.node 483 (.node 451 (.node 435 .leaf .leaf) .leaf) (.node 579 (.node 531 .leaf .leaf) .leaf)) (.node 915 (.node 803 (.node 627 .leaf .leaf) .leaf) (.node 963 .leaf .leaf)))) (.node 2211 (.node 1507 (.node 1107 (.node 1059 (.node 1011 .leaf .leaf) .leaf) (.node 1331 (.node 1155 .leaf .leaf) .leaf)) (.node 1859 (.node 1683 (.node 1635 .leaf .leaf) .leaf) (.node 2035 .leaf .leaf))) (.node 3091 (.node 2739 (.node 2563 (.node 2387 .leaf .leaf) .leaf) (.node 2915 (.node 2835 .leaf .leaf) .leaf)) (.node 9075 (.node 4675 (.node 3267 .leaf .leaf) .leaf) (.node 22275 .leaf .leaf))))) (.node 20625 (.node 897 (.node 273 (.node 161 (.node 113 (.node 49 (.node 33 .leaf .leaf) (.node 65 .leaf .leaf)) (.node 145 (.node 129 .leaf .leaf) .leaf)) (.node 209 (.node 193 (.node 177 .leaf .leaf) .leaf) (.node 241 (.node 225 .leaf .leaf) .leaf))) (.node 465 (.node 369 (.node 321 (.node 289 .leaf .leaf) (.node 337 .leaf .leaf)) (.node 417 (.node 385 .leaf .leaf) .leaf)) (.node 609 (.node 561 (.node 513 .leaf .leaf) .leaf) (.node 849 (.node 737 .leaf .leaf) .leaf)))) (.node 2145 (.node 1185 (.node 1041 (.node 945 (.node 913 .leaf .leaf) (.node 993 .leaf .leaf)) (.node 1137 (.node 1089 .leaf .leaf) .leaf)) (.node 1617 (.node 1441 (.node 1265 .leaf .leaf) .leaf) (.node 1969 (.node 1793 .leaf .leaf) .leaf))) (.node 3025 (.node 2625 (.node 2497 (.node 2321 .leaf .leaf) .leaf) (.node 2849 (.node 2673 .leaf .leaf) .leaf)) (.node 4257 (.node 3729 (.node 3201 .leaf .leaf) .leaf) (.node 20625 (.node 4785 .leaf .leaf) .leaf))))) (.node 20577 (.node 1633 (.node 817 (.node 401 (.node 193 (.node 97 (.node 49 (.node 17 (.node 1 .leaf .leaf) (.node 33 .leaf .leaf)) (.node 81 (.node 65 .leaf .leaf) .leaf)) (.node 145 (.node 129 (.node 113 .leaf .leaf) .leaf) (.node 177 (.node 161 .leaf .leaf) .leaf))) (.node 305 (.node 257 (.node 225 (.node 209 .leaf .leaf) (.node 241 .leaf .leaf)) (.node 289 (.node 273 .leaf .leaf) .leaf)) (.node 353 (.node 337 (.node 321 .leaf .leaf) .leaf) (.node 385 (.node 369 .leaf .leaf) .leaf)))) (.node 609 (.node 513 (.node 465 (.node 433 (.node 417 .leaf .leaf) (.node 449 .leaf .leaf)) (.node 497 (.node 481 .leaf .leaf) .leaf)) (.node 561 (.node 545 (.node 529 .leaf .leaf) .leaf) (.node 593 (.node 577 .leaf .leaf) .leaf))) (.node 721 (.node 673 (.node 641 (.node 625 .leaf .leaf) (.node 657 .leaf .leaf)) (.node 705 (.node 689 .leaf .leaf) .leaf)) (.node 769 (.node 753 (.node 737 .leaf .leaf) .leaf) (.node 801 (.node 785 .leaf .leaf) .leaf))))) (.node 1233 (.node 1025 (.node 929 (.node 881 (.node 849 (.node 833 .leaf .leaf) (.node 865 .leaf .leaf)) (.node 913 (.node 897 .leaf .leaf) .leaf)) (.node 977 (.node 961 (.node 945 .leaf .leaf) .leaf) (.node 1009 (.node 993 .leaf .leaf) .leaf))) (.node 1137 (.node 1089 (.node 1057 (.node 1041 .leaf .leaf) (.node 1073 .leaf .leaf)) (.node 1121 (.node 1105 .leaf .leaf) .leaf)) (.node 1185 (.node 1169 (.node 1153 .leaf .leaf) .leaf) (.node 1217 (.node 1201 .leaf .leaf) .leaf)))) (.node 1441 (.node 1345 (.node 1297 (.node 1265 (.node 1249 .leaf .leaf) (.node 1281 .leaf .leaf)) (.node 1329 (.node 1313 .leaf .leaf) .leaf)) (.node 1393 (.node 1377 (.node 1361 .leaf .leaf) .leaf) (.node 1425 (.node 1409 .leaf .leaf) .leaf))) (.node 1537 (.node 1489 (.node 1473 (.node 1457 .leaf .leaf) .leaf) (.node 1521 (.node 1505 .leaf .leaf) .leaf)) (.node 1585 (.node 1569 (.node 1553 .leaf .leaf) .leaf) (.node 1617 (.node 1601 .leaf .leaf) .leaf)))))) (.node 2465 (.node 2049 (.node 1841 (.node 1745 (.node 1697 (.node 1665 (.node 1649 .leaf .leaf) (.node 1681 .leaf .leaf)) (.node 1729 (.node 1713 .leaf .leaf) .leaf)) (.node 1793 (.node 1777 (.node 1761 .leaf .leaf) .leaf) (.node 1825 (.node 1809 .leaf .leaf) .leaf))) (.node 1953 (.node 1905 (.node 1873 (.node 1857 .leaf .leaf) (.node 1889 .leaf .leaf)) (.node 1937 (.node 1921 .leaf .leaf) .leaf)) (.node 2001 (.node 1985 (.node 1969 .leaf .leaf) .leaf) (.node 2033 (.node 2017 .leaf .leaf) .leaf)))) (.node 2257 (.node 2161 (.node 2113 (.node 2081 (.node 2065 .leaf .leaf) (.node 2097 .leaf .leaf)) (.node 2145 (.node 2129 .leaf .leaf) .leaf)) (.node 2209 (.node 2193 (.node 2177 .leaf .leaf) .leaf) (.node 2241 (.node 2225 .leaf .leaf) .leaf))) (.node 2369 (.node 2321 (.node 2289 (.node 2273 .leaf .leaf) (.node 2305 .leaf .leaf)) (.node 2353 (.node 2337 .leaf .leaf) .leaf)) (.node 2417 (.node 2401 (.node 2385 .leaf .leaf) .leaf) (.node 2449 (.node 2433 .leaf .leaf) .leaf))))) (.node 2881 (.node 2673 (.node 2577 (.node 2529 (.node 2497 (.node 2481 .leaf .leaf) (.node 2513 .leaf .leaf)) (.node 2561 (.node 2545 .leaf .leaf) .leaf)) (.node 2625 (.node 2609 (.node 2593 .leaf .leaf) .leaf) (.node 2657 (.node 2641 .leaf .leaf) .leaf))) (.node 2785 (.node 2737 (.node 2705 (.node 2689 .leaf .leaf) (.node 2721 .leaf .leaf)) (.node 2769 (.node 2753 .leaf .leaf) .leaf)) (.node 2833 (.node 2817 (.node 2801 .leaf .leaf) .leaf) (.node 2865 (.node 2849 .leaf .leaf) .leaf)))) (.node 3089 (.node 2993 (.node 2945 (.node 2913 (.node 2897 .leaf .leaf) (.node 2929 .leaf .leaf)) (.node 2977 (.node 2961 .leaf .leaf) .leaf)) (.node 3041 (.node 3025 (.node 3009 .leaf .leaf) .leaf) (.node 3073 (.node 3057 .leaf .leaf) .leaf))) (.node 3185 (.node 3137 (.node 3121 (.node 3105 .leaf .leaf) .leaf) (.node 3169 (.node 3153 .leaf .leaf) .leaf)) (.node 3233 (.node 3217 (.node 3201 .leaf .leaf) .leaf) (.node 20577 (.node 3249 .leaf .leaf) .leaf))))))) .leaf .leaf) (.node 21609 (.node 2585 (.node 1289 (.node 649 (.node 329 (.node 169 (.node 89 (.node 41 (.node 25 (.node 9 .leaf .leaf) .leaf) (.node 73 (.node 57 .leaf .leaf) .leaf)) (.node 137 (.node 121 (.node 105 .leaf .leaf) .leaf) (.node 153 .leaf .leaf))) (.node 249 (.node 217 (.node 201 (.node 185 .leaf .leaf) .leaf) (.node 233 .leaf .leaf)) (.node 297 (.node 281 (.node 265 .leaf .leaf) .leaf) (.node 313 .leaf .leaf)))) (.node 489 (.node 409 (.node 377 (.node 361 (.node 345 .leaf .leaf) .leaf) (.node 393 .leaf .leaf)) (.node 457 (.node 441 (.node 425 .leaf .leaf) .leaf) (.node 473 .leaf .leaf))) (.node 569 (.node 537 (.node 521 (.node 505 .leaf .leaf) .leaf) (.node 553 .leaf .leaf)) (.node 617 (.node 601 (.node 585 .leaf .leaf) .leaf) (.node 633 .leaf .leaf))))) (.node 969 (.node 809 (.node 729 (.node 697 (.node 681 (.node 665 .leaf .leaf) .leaf) (.node 713 .leaf .leaf)) (.node 777 (.node 761 (.node 745 .leaf .leaf) .leaf) (.node 793 .leaf .leaf))) (.node 889 (.node 857 (.node 841 (.node 825 .leaf .leaf) .leaf) (.node 873 .leaf .leaf)) (.node 937 (.node 921 (.node 905 .leaf .leaf) .leaf) (.node 953 .leaf .leaf)))) (.node 1129 (.node 1049 (.node 1017 (.node 1001 (.node 985 .leaf .leaf) .leaf) (.node 1033 .leaf .leaf)) (.node 1097 (.node 1081 (.node 1065 .leaf .leaf) .leaf) (.node 1113 .leaf .leaf))) (.node 1209 (.node 1177 (.node 1161 (.node 1145 .leaf .leaf) .leaf) (.node 1193 .leaf .leaf)) (.node 1257 (.node 1241 (.node 1225 .leaf .leaf) .leaf) (.node 1273 .leaf .leaf)))))) (.node 1945 (.node 1625 (.node 1465 (.node 1385 (.node 1337 (.node 1321 (.node 1305 .leaf .leaf) .leaf) (.node 1369 (.node 1353 .leaf .leaf) .leaf)) (.node 1433 (.node 1417 (.node 1401 .leaf .leaf) .leaf) (.node 1449 .leaf .leaf))) (.node 1545 (.node 1513 (.node 1497 (.node 1481 .leaf .leaf) .leaf) (.node 1529 .leaf .leaf)) (.node 1593 (.node 1577 (.node 1561 .leaf .leaf) .leaf) (.node 1609 .leaf .leaf)))) (.node 1785 (.node 1705 (.node 1673 (.node 1657 (.node 1641 .leaf .leaf) .leaf) (.node 1689 .leaf .leaf)) (.node 1753 (.node 1737 (.node 1721 .leaf .leaf) .leaf) (.node 1769 .leaf .leaf))) (.node 1865 (.node 1833 (.node 1817 (.node 1801 .leaf .leaf) .leaf) (.node 1849 .leaf .leaf)) (.node 1913 (.node 1897 (.node 1881 .leaf .leaf) .leaf) (.node 1929 .leaf .leaf))))) (.node 2265 (.node 2105 (.node 2025 (.node 1993 (.node 1977 (.node 1961 .leaf .leaf) .leaf) (.node 2009 .leaf .leaf)) (.node 2073 (.node 2057 (.node 2041 .leaf .leaf) .leaf) (.node 2089 .leaf .leaf))) (.node 2185 (.node 2153 (.node 2137 (.node 2121 .leaf .leaf) .leaf) (.node 2169 .leaf .leaf)) (.node 2233 (.node 2217 (.node 2201 .leaf .leaf) .leaf) (.node 2249 .leaf .leaf)))) (.node 2425 (.node 2345 (.node 2313 (.node 2297 (.node 2281 .leaf .leaf) .leaf) (.node 2329 .leaf .leaf)) (.node 2393 (.node 2377 (.node 2361 .leaf .leaf) .leaf) (.node 2409 .leaf .leaf))) (.node 2505 (.node 2473 (.node 2457 (.node 2441 .leaf .leaf) .leaf) (.node 2489 .leaf .leaf)) (.node 2553 (.node 2537 (.node 2521 .leaf .leaf) .leaf) (.node 2569 .leaf .leaf))))))) (.node 3881 (.node 3241 (.node 2921 (.node 2761 (.node 2681 (.node 2633 (.node 2617 (.node 2601 .leaf .leaf) .leaf) (.node 2665 (.node 2649 .leaf .leaf) .leaf)) (.node 2729 (.node 2713 (.node 2697 .leaf .leaf) .leaf) (.node 2745 .leaf .leaf))) (.node 2841 (.node 2809 (.node 2793 (.node 2777 .leaf .leaf) .leaf) (.node 2825 .leaf .leaf)) (.node 2889 (.node 2873 (.node 2857 .leaf .leaf) .leaf) (.node 2905 .leaf .leaf)))) (.node 3081 (.node 3001 (.node 2969 (.node 2953 (.node 2937 .leaf .leaf) .leaf) (.node 2985 .leaf .leaf)) (.node 3049 (.node 3033 (.node 3017 .leaf .leaf) .leaf) (.node 3065 .leaf .leaf))) (.node 3161 (.node 3129 (.node 3113 (.node 3097 .leaf .leaf) .leaf) (.node 3145 .leaf .leaf)) (.node 3209 (.node 3193 (.node 3177 .leaf .leaf) .leaf) (.node 3225 .leaf .leaf))))) (.node 3561 (.node 3401 (.node 3321 (.node 3289 (.node 3273 (.node 3257 .leaf .leaf) .leaf) (.node 3305 .leaf .leaf)) (.node 3369 (.node 3353 (.node 3337 .leaf .leaf) .leaf) (.node 3385 .leaf .leaf))) (.node 3481 (.node 3449 (.node 3433 (.node 3417 .leaf .leaf) .leaf) (.node 3465 .leaf .leaf)) (.node 3529 (.node 3513 (.node 3497 .leaf .leaf) .leaf) (.node 3545 .leaf .leaf)))) (.node 3721 (.node 3641 (.node 3609 (.node 3593 (.node 3577 .leaf .leaf) .leaf) (.node 3625 .leaf .leaf)) (.node 3689 (.node 3673 (.node 3657 .leaf .leaf) .leaf) (.node 3705 .leaf .leaf))) (.node 3801 (.node 3769 (.node 3753 (.node 3737 .leaf .leaf) .leaf) (.node 3785 .leaf .leaf)) (.node 3849 (.node 3833 (.node 3817 .leaf .leaf) .leaf) (.node 3865 .leaf .leaf)))))) (.node 4537 (.node 4217 (.node 4057 (.node 3977 (.node 3929 (.node 3913 (.node 3897 .leaf .leaf) .leaf) (.node 3961 (.node 3945 .leaf .leaf) .leaf)) (.node 4025 (.node 4009 (.node 3993 .leaf .leaf) .leaf) (.node 4041 .leaf .leaf))) (.node 4137 (.node 4105 (.node 4089 (.node 4073 .leaf .leaf) .leaf) (.node 4121 .leaf .leaf)) (.node 4185 (.node 4169 (.node 4153 .leaf .leaf) .leaf) (.node 4201 .leaf .leaf)))) (.node 4377 (.node 4297 (.node 4265 (.node 4249 (.node 4233 .leaf .leaf) .leaf) (.node 4281 .leaf .leaf)) (.node 4345 (.node 4329 (.node 4313 .leaf .leaf) .leaf) (.node 4361 .leaf .leaf))) (.node 4457 (.node 4425 (.node 4409 (.node 4393 .leaf .leaf) .leaf) (.node 4441 .leaf .leaf)) (.node 4505 (.node 4489 (.node 4473 .leaf .leaf) .leaf) (.node 4521 .leaf .leaf))))) (.node 4857 (.node 4697 (.node 4617 (.node 4585 (.node 4569 (.node 4553 .leaf .leaf) .leaf) (.node 4601 .leaf .leaf)) (.node 4665 (.node 4649 (.node 4633 .leaf .leaf) .leaf) (.node 4681 .leaf .leaf))) (.node 4777 (.node 4745 (.node 4729 (.node 4713 .leaf .leaf) .leaf) (.node 4761 .leaf .leaf)) (.node 4825 (.node 4809 (.node 4793 .leaf .leaf) .leaf) (.node 4841 .leaf .leaf)))) (.node 5017 (.node 4937 (.node 4905 (.node 4889 (.node 4873 .leaf .leaf) .leaf) (.node 4921 .leaf .leaf)) (.node 4985 (.node 4969 (.node 4953 .leaf .leaf) .leaf) (.node 5001 .leaf .leaf))) (.node 5097 (.node 5065 (.node 5049 (.node 5033 .leaf .leaf) .leaf) (.node 5081 .leaf .leaf)) (.node 5145 (.node 5129 (.node 5113 .leaf .leaf) .leaf) (.node 21609 .leaf .leaf)))))))) .leaf .leaf)) (.node 23625 (.node 825 (.node 425 (.node 233 (.node 137 (.node 89 (.node 57 (.node 25 .leaf .leaf) (.node 73 .leaf .leaf)) (.node 121 (.node 105 .leaf .leaf) .leaf)) (.node 185 (.node 169 (.node 153 .leaf .leaf) .leaf) (.node 217 (.node 201 .leaf .leaf) .leaf))) (.node 329 (.node 281 (.node 265 (.node 249 .leaf .leaf) .leaf) (.node 313 (.node 297 .leaf .leaf) .leaf)) (.node 377 (.node 361 (.node 345 .leaf .leaf) .leaf) (.node 409 (.node 393 .leaf .leaf) .leaf)))) (.node 633 (.node 537 (.node 489 (.node 457 (.node 441 .leaf .leaf) (.node 473 .leaf .leaf)) (.node 521 (.node 505 .leaf .leaf) .leaf)) (.node 585 (.node 569 (.node 553 .leaf .leaf) .leaf) (.node 617 (.node 601 .leaf .leaf) .leaf))) (.node 729 (.node 681 (.node 665 (.node 649 .leaf .leaf) .leaf) (.node 713 (.node 697 .leaf .leaf) .leaf)) (.node 777 (.node 761 (.node 745 .leaf .leaf) .leaf) (.node 809 (.node 793 .leaf .leaf) .leaf))))) (.node 2345 (.node 1113 (.node 937 (.node 889 (.node 857 (.node 841 .leaf .leaf) (.node 873 .leaf .leaf)) (.node 921 (.node 905 .leaf .leaf) .leaf)) (.node 985 (.node 969 (.node 953 .leaf .leaf) .leaf) (.node 1017 (.node 1001 .leaf .leaf) .leaf))) (.node 1673 (.node 1337 (.node 1305 (.node 1225 .leaf .leaf) .leaf) (.node 1561 (.node 1449 .leaf .leaf) .leaf)) (.node 2009 (.node 1897 (.node 1785 .leaf .leaf) .leaf) (.node 2233 (.node 2121 .leaf .leaf) .leaf)))) (.node 2905 (.node 2681 (.node 2633 (.node 2569 (.node 2457 .leaf .leaf) .leaf) (.node 2665 (.node 2649 .leaf .leaf) .leaf)) (.node 2729 (.node 2713 (.node 2697 .leaf .leaf) .leaf) (.node 2793 (.node 2745 .leaf .leaf) .leaf))) (.node 3465 (.node 3129 (.node 3033 (.node 3017 .leaf .leaf) .leaf) (.node 3353 (.node 3241 .leaf .leaf) .leaf)) (.node 5625 (.node 5481 (.node 3625 .leaf .leaf) .leaf) (.node 23625 (.node 9625 .leaf .leaf) .leaf)))))) (.node 22869 (.node 2709 (.node 2549 (.node 645 (.node 629 .leaf .leaf) .leaf) (.node 2597 (.node 2565 .leaf .leaf) .leaf)) (.node 9317 (.node 5445 (.node 3509 .leaf .leaf) .leaf) (.node 22869 .leaf .leaf))) .leaf .leaf) .leaf)) (.node 38259 (.node 771 (.node 195 (.node 115 (.node 83 (.node 67 .leaf .leaf) (.node 99 .leaf .leaf)) (.node 147 (.node 131 .leaf .leaf) .leaf)) (.node 515 (.node 483 (.node 403 .leaf .leaf) (.node 499 .leaf .leaf)) (.node 611 (.node 531 .leaf .leaf) .leaf))) (.node 4275 (.node 1635 (.node 803 (.node 787 .leaf .leaf) (.node 819 .leaf .leaf)) (.node 4259 (.node 3379 .leaf .leaf) .leaf)) (.node 6867 (.node 4563 (.node 4355 .leaf .leaf) (.node 5123 .leaf .leaf)) (.node 38259 (.node 15587 .leaf .leaf) .leaf)))) (.node 37665 (.node 961 (.node 385 (.node 225 (.node 129 (.node 33 (.node 17 .leaf .leaf) (.node 65 .leaf .leaf)) (.node 193 (.node 161 .leaf .leaf) (.node 209 .leaf .leaf))) (.node 289 (.node 257 (.node 241 .leaf .leaf) (.node 273 .leaf .leaf)) (.node 337 (.node 321 .leaf .leaf) .leaf))) (.node 577 (.node 481 (.node 417 (.node 401 .leaf .leaf) (.node 465 .leaf .leaf)) (.node 529 (.node 497 .leaf .leaf) (.node 561 .leaf .leaf))) (.node 897 (.node 737 (.node 657 .leaf .leaf) (.node 881 .leaf .leaf)) (.node 945 (.node 913 .leaf .leaf) .leaf)))) (.node 2673 (.node 1745 (.node 1377 (.node 1089 (.node 1025 .leaf .leaf) (.node 1105 .leaf .leaf)) (.node 1521 (.node 1457 .leaf .leaf) (.node 1713 .leaf .leaf))) (.node 1985 (.node 1905 (.node 1825 .leaf .leaf) (.node 1953 .leaf .leaf)) (.node 2145 (.node 2065 .leaf .leaf) .leaf))) (.node 5265 (.node 4385 (.node 4225 (.node 2945 .leaf .leaf) (.node 4305 .leaf .leaf)) (.node 4545 (.node 4465 .leaf .leaf) .leaf)) (.node 12865 (.node 7905 (.node 5425 .leaf .leaf) (.node 10385 .leaf .leaf)) (.node 37665 (.node 15345 .leaf .leaf) .leaf))))) (.node 25725 (.node 2525 (.node 525 (.node 253 (.node 77 (.node 61 .leaf .leaf) (.node 125 .leaf .leaf)) (.node 461 (.node 429 .leaf .leaf) (.node 477 .leaf .leaf))) (.node 1325 (.node 605 (.node 589 .leaf .leaf) (.node 925 .leaf .leaf)) (.node 2125 (.node 1725 .leaf .leaf) .leaf))) (.node 4125 (.node 2989 (.node 2877 (.node 2861 .leaf .leaf) (.node 2925 .leaf .leaf)) (.node 3725 (.node 3325 .leaf .leaf) (.node 3773 .leaf .leaf))) (.node 5725 (.node 4925 (.node 4525 .leaf .leaf) (.node 5325 .leaf .leaf)) (.node 25725 (.node 6125 .leaf .leaf) .leaf)))) .leaf .leaf) .leaf) (.node 46875 (.node 4123 (.node 2059 (.node 1035 (.node 523 (.node 267 (.node 139 (.node 75 (.node 43 (.node 27 (.node 11 .leaf .leaf) .leaf) (.node 59 .leaf .leaf)) (.node 107 (.node 91 .leaf .leaf) (.node 123 .leaf .leaf))) (.node 203 (.node 171 (.node 155 .leaf .leaf) (.node 187 .leaf .leaf)) (.node 235 (.node 219 .leaf .leaf) (.node 251 .leaf .leaf)))) (.node 395 (.node 331 (.node 299 (.node 283 .leaf .leaf) (.node 315 .leaf .leaf)) (.node 363 (.node 347 .leaf .leaf) (.node 379 .leaf .leaf))) (.node 459 (.node 427 (.node 411 .leaf .leaf) (.node 443 .leaf .leaf)) (.node 491 (.node 475 .leaf .leaf) (.node 507 .leaf .leaf))))) (.node 779 (.node 651 (.node 587 (.node 555 (.node 539 .leaf .leaf) (.node 571 .leaf .leaf)) (.node 619 (.node 603 .leaf .leaf) (.node 635 .leaf .leaf))) (.node 715 (.node 683 (.node 667 .leaf .leaf) (.node 699 .leaf .leaf)) (.node 747 (.node 731 .leaf .leaf) (.node 763 .leaf .leaf)))) (.node 907 (.node 843 (.node 811 (.node 795 .leaf .leaf) (.node 827 .leaf .leaf)) (.node 875 (.node 859 .leaf .leaf) (.node 891 .leaf .leaf))) (.node 971 (.node 939 (.node 923 .leaf .leaf) (.node 955 .leaf .leaf)) (.node 1003 (.node 987 .leaf .leaf) (.node 1019 .leaf .leaf)))))) (.node 1547 (.node 1291 (.node 1163 (.node 1099 (.node 1067 (.node 1051 .leaf .leaf) (.node 1083 .leaf .leaf)) (.node 1131 (.node 1115 .leaf .leaf) (.node 1147 .leaf .leaf))) (.node 1227 (.node 1195 (.node 1179 .leaf .leaf) (.node 1211 .leaf .leaf)) (.node 1259 (.node 1243 .leaf .leaf) (.node 1275 .leaf .leaf)))) (.node 1419 (.node 1355 (.node 1323 (.node 1307 .leaf .leaf) (.node 1339 .leaf .leaf)) (.node 1387 (.node 1371 .leaf .leaf) (.node 1403 .leaf .leaf))) (.node 1483 (.node 1451 (.node 1435 .leaf .leaf) (.node 1467 .leaf .leaf)) (.node 1515 (.node 1499 .leaf .leaf) (.node 1531 .leaf .leaf))))) (.node 1803 (.node 1675 (.node 1611 (.node 1579 (.node 1563 .leaf .leaf) (.node 1595 .leaf .leaf)) (.node 1643 (.node 1627 .leaf .leaf) (.node 1659 .leaf .leaf))) (.node 1739 (.node 1707 (.node 1691 .leaf .leaf) (.node 1723 .leaf .leaf)) (.node 1771 (.node 1755 .leaf .leaf) (.node 1787 .leaf .leaf)))) (.node 1931 (.node 1867 (.node 1835 (.node 1819 .leaf .leaf) (.node 1851 .leaf .leaf)) (.node 1899 (.node 1883 .leaf .leaf) (.node 1915 .leaf .leaf))) (.node 1995 (.node 1963 (.node 1947 .leaf .leaf) (.node 1979 .leaf .leaf)) (.node 2027 (.node 2011 .leaf .leaf) (.node 2043 .leaf .leaf))))))) (.node 3099 (.node 2587 (.node 2331 (.node 2203 (.node 2139 (.node 2107 (.node 2091 (.node 2075 .leaf .leaf) .leaf) (.node 2123 .leaf .leaf)) (.node 2171 (.node 2155 .leaf .leaf) (.node 2187 .leaf .leaf))) (.node 2267 (.node 2235 (.node 2219 .leaf .leaf) (.node 2251 .leaf .leaf)) (.node 2299 (.node 2283 .leaf .leaf) (.node 2315 .leaf .leaf)))) (.node 2459 (.node 2395 (.node 2363 (.node 2347 .leaf .leaf) (.node 2379 .leaf .leaf)) (.node 2427 (.node 2411 .leaf .leaf) (.node 2443 .leaf .leaf))) (.node 2523 (.node 2491 (.node 2475 .leaf .leaf) (.node 2507 .leaf .leaf)) (.node 2555 (.node 2539 .leaf .leaf) (.node 2571 .leaf .leaf))))) (.node 2843 (.node 2715 (.node 2651 (.node 2619 (.node 2603 .leaf .leaf) (.node 2635 .leaf .leaf)) (.node 2683 (.node 2667 .leaf .leaf) (.node 2699 .leaf .leaf))) (.node 2779 (.node 2747 (.node 2731 .leaf .leaf) (.node 2763 .leaf .leaf)) (.node 2811 (.node 2795 .leaf .leaf) (.node 2827 .leaf .leaf)))) (.node 2971 (.node 2907 (.node 2875 (.node 2859 .leaf .leaf) (.node 2891 .leaf .leaf)) (.node 2939 (.node 2923 .leaf .leaf) (.node 2955 .leaf .leaf))) (.node 3035 (.node 3003 (.node 2987 .leaf .leaf) (.node 3019 .leaf .leaf)) (.node 3067 (.node 3051 .leaf .leaf) (.node 3083 .leaf .leaf)))))) (.node 3611 (.node 3355 (.node 3227 (.node 3163 (.node 3131 (.node 3115 .leaf .leaf) (.node 3147 .leaf .leaf)) (.node 3195 (.node 3179 .leaf .leaf) (.node 3211 .leaf .leaf))) (.node 3291 (.node 3259 (.node 3243 .leaf .leaf) (.node 3275 .leaf .leaf)) (.node 3323 (.node 3307 .leaf .leaf) (.node 3339 .leaf .leaf)))) (.node 3483 (.node 3419 (.node 3387 (.node 3371 .leaf .leaf) (.node 3403 .leaf .leaf)) (.node 3451 (.node 3435 .leaf .leaf) (.node 3467 .leaf .leaf))) (.node 3547 (.node 3515 (.node 3499 .leaf .leaf) (.node 3531 .leaf .leaf)) (.node 3579 (.node 3563 .leaf .leaf) (.node 3595 .leaf .leaf))))) (.node 3867 (.node 3739 (.node 3675 (.node 3643 (.node 3627 .leaf .leaf) (.node 3659 .leaf .leaf)) (.node 3707 (.node 3691 .leaf .leaf) (.node 3723 .leaf .leaf))) (.node 3803 (.node 3771 (.node 3755 .leaf .leaf) (.node 3787 .leaf .leaf)) (.node 3835 (.node 3819 .leaf .leaf) (.node 3851 .leaf .leaf)))) (.node 3995 (.node 3931 (.node 3899 (.node 3883 .leaf .leaf) (.node 3915 .leaf .leaf)) (.node 3963 (.node 3947 .leaf .leaf) (.node 3979 .leaf .leaf))) (.node 4059 (.node 4027 (.node 4011 .leaf .leaf) (.node 4043 .leaf .leaf)) (.node 4091 (.node 4075 .leaf .leaf) (.node 4107 .leaf .leaf)))))))) (.node 6187 (.node 5163 (.node 4651 (.node 4395 (.node 4267 (.node 4203 (.node 4171 (.node 4155 (.node 4139 .leaf .leaf) .leaf) (.node 4187 .leaf .leaf)) (.node 4235 (.node 4219 .leaf .leaf) (.node 4251 .leaf .leaf))) (.node 4331 (.node 4299 (.node 4283 .leaf .leaf) (.node 4315 .leaf .leaf)) (.node 4363 (.node 4347 .leaf .leaf) (.node 4379 .leaf .leaf)))) (.node 4523 (.node 4459 (.node 4427 (.node 4411 .leaf .leaf) (.node 4443 .leaf .leaf)) (.node 4491 (.node 4475 .leaf .leaf) (.node 4507 .leaf .leaf))) (.node 4587 (.node 4555 (.node 4539 .leaf .leaf) (.node 4571 .leaf .leaf)) (.node 4619 (.node 4603 .leaf .leaf) (.node 4635 .leaf .leaf))))) (.node 4907 (.node 4779 (.node 4715 (.node 4683 (.node 4667 .leaf .leaf) (.node 4699 .leaf .leaf)) (.node 4747 (.node 4731 .leaf .leaf) (.node 4763 .leaf .leaf))) (.node 4843 (.node 4811 (.node 4795 .leaf .leaf) (.node 4827 .leaf .leaf)) (.node 4875 (.node 4859 .leaf .leaf) (.node 4891 .leaf .leaf)))) (.node 5035 (.node 4971 (.node 4939 (.node 4923 .leaf .leaf) (.node 4955 .leaf .leaf)) (.node 5003 (.node 4987 .leaf .leaf) (.node 5019 .leaf .leaf))) (.node 5099 (.node 5067 (.node 5051 .leaf .leaf) (.node 5083 .leaf .leaf)) (.node 5131 (.node 5115 .leaf .leaf) (.node 5147 .leaf .leaf)))))) (.node 5675 (.node 5419 (.node 5291 (.node 5227 (.node 5195 (.node 5179 .leaf .leaf) (.node 5211 .leaf .leaf)) (.node 5259 (.node 5243 .leaf .leaf) (.node 5275 .leaf .leaf))) (.node 5355 (.node 5323 (.node 5307 .leaf .leaf) (.node 5339 .leaf .leaf)) (.node 5387 (.node 5371 .leaf .leaf) (.node 5403 .leaf .leaf)))) (.node 5547 (.node 5483 (.node 5451 (.node 5435 .leaf .leaf) (.node 5467 .leaf .leaf)) (.node 5515 (.node 5499 .leaf .leaf) (.node 5531 .leaf .leaf))) (.node 5611 (.node 5579 (.node 5563 .leaf .leaf) (.node 5595 .leaf .leaf)) (.node 5643 (.node 5627 .leaf .leaf) (.node 5659 .leaf .leaf))))) (.node 5931 (.node 5803 (.node 5739 (.node 5707 (.node 5691 .leaf .leaf) (.node 5723 .leaf .leaf)) (.node 5771 (.node 5755 .leaf .leaf) (.node 5787 .leaf .leaf))) (.node 5867 (.node 5835 (.node 5819 .leaf .leaf) (.node 5851 .leaf .leaf)) (.node 5899 (.node 5883 .leaf .leaf) (.node 5915 .leaf .leaf)))) (.node 6059 (.node 5995 (.node 5963 (.node 5947 .leaf .leaf) (.node 5979 .leaf .leaf)) (.node 6027 (.node 6011 .leaf .leaf) (.node 6043 .leaf .leaf))) (.node 6123 (.node 6091 (.node 6075 .leaf .leaf) (.node 6107 .leaf .leaf)) (.node 6155 (.node 6139 .leaf .leaf) (.node 6171 .leaf .leaf))))))) (.node 7899 (.node 6715 (.node 6459 (.node 6331 (.node 6267 (.node 6235 (.node 6219 (.node 6203 .leaf .leaf) .leaf) (.node 6251 .leaf .leaf)) (.node 6299 (.node 6283 .leaf .leaf) (.node 6315 .leaf .leaf))) (.node 6395 (.node 6363 (.node 6347 .leaf .leaf) (.node 6379 .leaf .leaf)) (.node 6427 (.node 6411 .leaf .leaf) (.node 6443 .leaf .leaf)))) (.node 6587 (.node 6523 (.node 6491 (.node 6475 .leaf .leaf) (.node 6507 .leaf .leaf)) (.node 6555 (.node 6539 .leaf .leaf) (.node 6571 .leaf .leaf))) (.node 6651 (.node 6619 (.node 6603 .leaf .leaf) (.node 6635 .leaf .leaf)) (.node 6683 (.node 6667 .leaf .leaf) (.node 6699 .leaf .leaf))))) (.node 7131 (.node 6843 (.node 6779 (.node 6747 (.node 6731 .leaf .leaf) (.node 6763 .leaf .leaf)) (.node 6811 (.node 6795 .leaf .leaf) (.node 6827 .leaf .leaf))) (.node 6939 (.node 6875 (.node 6859 .leaf .leaf) (.node 6891 .leaf .leaf)) (.node 7035 (.node 6987 .leaf .leaf) (.node 7083 .leaf .leaf)))) (.node 7515 (.node 7323 (.node 7227 (.node 7179 .leaf .leaf) (.node 7275 .leaf .leaf)) (.node 7419 (.node 7371 .leaf .leaf) (.node 7467 .leaf .leaf))) (.node 7707 (.node 7611 (.node 7563 .leaf .leaf) (.node 7659 .leaf .leaf)) (.node 7803 (.node 7755 .leaf .leaf) (.node 7851 .leaf .leaf)))))) (.node 9435 (.node 8667 (.node 8283 (.node 8091 (.node 7995 (.node 7947 .leaf .leaf) (.node 8043 .leaf .leaf)) (.node 8187 (.node 8139 .leaf .leaf) (.node 8235 .leaf .leaf))) (.node 8475 (.node 8379 (.node 8331 .leaf .leaf) (.node 8427 .leaf .leaf)) (.node 8571 (.node 8523 .leaf .leaf) (.node 8619 .leaf .leaf)))) (.node 9051 (.node 8859 (.node 8763 (.node 8715 .leaf .leaf) (.node 8811 .leaf .leaf)) (.node 8955 (.node 8907 .leaf .leaf) (.node 9003 .leaf .leaf))) (.node 9243 (.node 9147 (.node 9099 .leaf .leaf) (.node 9195 .leaf .leaf)) (.node 9339 (.node 9291 .leaf .leaf) (.node 9387 .leaf .leaf))))) (.node 10203 (.node 9819 (.node 9627 (.node 9531 (.node 9483 .leaf .leaf) (.node 9579 .leaf .leaf)) (.node 9723 (.node 9675 .leaf .leaf) (.node 9771 .leaf .leaf))) (.node 10011 (.node 9915 (.node 9867 .leaf .leaf) (.node 9963 .leaf .leaf)) (.node 10107 (.node 10059 .leaf .leaf) (.node 10155 .leaf .leaf)))) (.node 10587 (.node 10395 (.node 10299 (.node 10251 .leaf .leaf) (.node 10347 .leaf .leaf)) (.node 10491 (.node 10443 .leaf .leaf) (.node 10539 .leaf .leaf))) (.node 10779 (.node 10683 (.node 10635 .leaf .leaf) (.node 10731 .leaf .leaf)) (.node 10875 (.node 10827 .leaf .leaf) (.node 46875 .leaf .leaf))))))))) (.node 38475 (.node 891 (.node 539 (.node 267 (.node 187 (.node 139 (.node 123 (.node 107 .leaf .leaf) .leaf) (.node 171 (.node 155 .leaf .leaf) .leaf)) (.node 235 (.node 219 (.node 203 .leaf .leaf) .leaf) (.node 251 .leaf .leaf))) (.node 363 (.node 315 (.node 299 (.node 283 .leaf .leaf) .leaf) (.node 347 (.node 331 .leaf .leaf) .leaf)) (.node 507 (.node 491 (.node 475 .leaf .leaf) .leaf) (.node 523 .leaf .leaf)))) (.node 715 (.node 635 (.node 587 (.node 571 (.node 555 .leaf .leaf) .leaf) (.node 619 (.node 603 .leaf .leaf) .leaf)) (.node 683 (.node 667 (.node 651 .leaf .leaf) .leaf) (.node 699 .leaf .leaf))) (.node 811 (.node 763 (.node 747 (.node 731 .leaf .leaf) .leaf) (.node 795 (.node 779 .leaf .leaf) .leaf)) (.node 859 (.node 843 (.node 827 .leaf .leaf) .leaf) (.node 875 .leaf .leaf))))) (.node 2603 (.node 1851 (.node 1771 (.node 1387 (.node 1275 (.node 1083 .leaf .leaf) .leaf) (.node 1755 (.node 1691 .leaf .leaf) .leaf)) (.node 1819 (.node 1803 (.node 1787 .leaf .leaf) .leaf) (.node 1835 .leaf .leaf))) (.node 1947 (.node 1899 (.node 1883 (.node 1867 .leaf .leaf) .leaf) (.node 1931 (.node 1915 .leaf .leaf) .leaf)) (.node 2299 (.node 2075 (.node 1995 .leaf .leaf) .leaf) (.node 2475 .leaf .leaf)))) (.node 4427 (.node 4283 (.node 3515 (.node 3211 (.node 2907 .leaf .leaf) .leaf) (.node 4123 (.node 3819 .leaf .leaf) .leaf)) (.node 4331 (.node 4315 (.node 4299 .leaf .leaf) .leaf) (.node 4347 .leaf .leaf))) (.node 5643 (.node 4875 (.node 4731 (.node 4475 .leaf .leaf) .leaf) (.node 5339 (.node 5035 .leaf .leaf) .leaf)) (.node 15675 (.node 8075 (.node 6075 .leaf .leaf) .leaf) (.node 38475 .leaf .leaf)))))) .leaf .leaf) .leaf))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def vTable : VTree := (.node 1083 (.node 171 (.node 123 .leaf .leaf) (.node 1083 .leaf .leaf)) (.node 325 (.node 325 .leaf .leaf) (.node 133 (.node 133 .leaf .leaf) (.node 57 (.node 57 (.node 9 .leaf .leaf) .leaf) vtLLLL vtLLLR) (.node 225 (.node 225 (.node 33 .leaf .leaf) .leaf) vtLLRL vtLLRR)) (.node 637 (.node 637 .leaf .leaf) (.node 485 (.node 485 .leaf .leaf) vtLRLL vtLRLR) (.node 837 (.node 341 (.node 117 (.node 101 .leaf .leaf) .leaf) (.node 837 .leaf .leaf)) vtLRRL vtLRRR))) (.node 3125 (.node 373 (.node 181 (.node 85 (.node 37 (.node 21 (.node 5 .leaf .leaf) .leaf) (.node 69 (.node 53 .leaf .leaf) .leaf)) (.node 133 (.node 117 (.node 101 .leaf .leaf) .leaf) (.node 165 (.node 149 .leaf .leaf) .leaf))) (.node 277 (.node 229 (.node 213 (.node 197 .leaf .leaf) .leaf) (.node 261 (.node 245 .leaf .leaf) .leaf)) (.node 325 (.node 309 (.node 293 .leaf .leaf) .leaf) (.node 357 (.node 341 .leaf .leaf) .leaf)))) (.node 565 (.node 469 (.node 421 (.node 405 (.node 389 .leaf .leaf) .leaf) (.node 453 (.node 437 .leaf .leaf) .leaf)) (.node 517 (.node 501 (.node 485 .leaf .leaf) .leaf) (.node 549 (.node 533 .leaf .leaf) .leaf))) (.node 661 (.node 613 (.node 597 (.node 581 .leaf .leaf) .leaf) (.node 645 (.node 629 .leaf .leaf) .leaf)) (.node 709 (.node 693 (.node 677 .leaf .leaf) .leaf) (.node 3125 (.node 725 .leaf .leaf) .leaf))))) (.node 1809 (.node 737 (.node 225 (.node 209 .leaf .leaf) .leaf) (.node 1809 .leaf .leaf)) (.node 1407 (.node 335 (.node 175 (.node 159 .leaf .leaf) .leaf) (.node 1407 .leaf .leaf)) vtRLLL vtRLLR) (.node 2375 (.node 551 (.node 247 .leaf .leaf) (.node 2375 .leaf .leaf)) vtRLRL vtRLRR)) (.node 6669 (.node 221 (.node 109 (.node 61 (.node 45 (.node 29 .leaf .leaf) .leaf) (.node 93 (.node 77 .leaf .leaf) .leaf)) (.node 157 (.node 141 (.node 125 .leaf .leaf) .leaf) (.node 189 (.node 173 .leaf .leaf) .leaf))) (.node 845 (.node 589 (.node 429 (.node 285 .leaf .leaf) .leaf) (.node 765 (.node 749 .leaf .leaf) .leaf)) (.node 1197 (.node 1053 (.node 893 .leaf .leaf) .leaf) (.node 6669 (.node 2717 .leaf .leaf) .leaf)))) (.node 4329 (.node 489 (.node 105 (.node 73 .leaf .leaf) (.node 169 .leaf .leaf)) (.node 777 (.node 585 .leaf .leaf) (.node 4329 .leaf .leaf))) vtRRLL vtRRLR) (.node 10647 (.node 455 (.node 279 (.node 167 (.node 87 .leaf .leaf) (.node 231 .leaf .leaf)) (.node 343 (.node 295 .leaf .leaf) .leaf)) (.node 1911 (.node 1239 (.node 1191 .leaf .leaf) (.node 1287 .leaf .leaf)) (.node 10647 (.node 2535 .leaf .leaf) .leaf))) vtRRRL vtRRRR))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem check_vtLLLL : vtLLLL.all (checkVEntry vTable) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem check_vtLLLR : vtLLLR.all (checkVEntry vTable) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem check_vtLLRL : vtLLRL.all (checkVEntry vTable) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem check_vtLLRR : vtLLRR.all (checkVEntry vTable) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem check_vtLRLL : vtLRLL.all (checkVEntry vTable) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem check_vtLRLR : vtLRLR.all (checkVEntry vTable) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem check_vtLRRL : vtLRRL.all (checkVEntry vTable) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem check_vtLRRR : vtLRRR.all (checkVEntry vTable) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem check_vtRLLL : vtRLLL.all (checkVEntry vTable) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem check_vtRLLR : vtRLLR.all (checkVEntry vTable) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem check_vtRLRL : vtRLRL.all (checkVEntry vTable) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem check_vtRLRR : vtRLRR.all (checkVEntry vTable) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem check_vtRRLL : vtRRLL.all (checkVEntry vTable) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem check_vtRRLR : vtRRLR.all (checkVEntry vTable) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem check_vtRRRL : vtRRRL.all (checkVEntry vTable) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem check_vtRRRR : vtRRRR.all (checkVEntry vTable) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem vTable_all_ok : vTable.all (checkVEntry vTable) = true := by
  conv_lhs => arg 2; rw [vTable]
  simp only [VTree.all, check_vtLLLL, check_vtLLLR, check_vtLLRL, check_vtLLRR, check_vtLRLL, check_vtLRLR, check_vtLRRL, check_vtLRRR, check_vtRLLL, check_vtRLLR, check_vtRLRL, check_vtRLRR, check_vtRRLL, check_vtRRLR, check_vtRRRL, check_vtRRRR]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem vTable_sound (M : SieveModel) :
    ∀ t s, vTable.lookup t = some s → ∀ k, M.Valid t k → s.mem k = true := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro s hlu k hvk
    have hchk := VTree.lookup_all vTable_all_ok hlu
    exact checkVEntry_sound M vTable ih hchk hvk

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkSylowSingleForK (vt : VTree) (h x k : Nat) : Bool :=
  listAny (fun d =>
    let hd := Nat.div h d
    let step := Nat.div (Nat.sub x 1) d
    if Nat.ble (Nat.add (Nat.add h (Nat.mul step hd)) 1) k then false
    else
      match vt.lookup hd with
      | none => true
      | some sc =>
        sc.any fun c =>
          let prod := Nat.mul step c
          if Nat.ble k prod then false
          else
            let w := Nat.sub k prod
            if Nat.ble (Nat.add h 1) w then false
            else inLiftBool vt 10 h d c w) (divisorsOdd (Nat.gcd h (Nat.sub x 1)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkSylowDoubleForK (vt : VTree) (h p k : Nat) : Bool :=
  let ds := divisorsOdd (Nat.gcd h (Nat.sub p 1))
  listAny (fun d =>
    listAny (fun e =>
      if Nat.ble (Nat.add e 1) d then false
      else
        listAny (fun z =>
          if !(Nat.beq (Nat.mod z d) 0) || !(Nat.beq (Nat.mod z e) 0) then false
          else
            let s1 := Nat.div (Nat.sub p 1) d
            let s2 := Nat.div (Nat.sub p 1) e
            let s3 := Nat.div (Nat.mul (Nat.sub p 1) (Nat.sub p 1)) z
            let hz := Nat.div h z
            let hd := Nat.div h d
            let he := Nat.div h e
            let maxB := Nat.add h (Nat.mul s2 he)
            let maxAB := Nat.add maxB (Nat.mul s1 hd)
            let maxAll := Nat.add maxAB (Nat.mul s3 hz)
            if Nat.ble (Nat.add maxAll 1) k then false
            else
              let zd := Nat.div z d
              let ze := Nat.div z e
              match vt.lookup hz, vt.lookup hd, vt.lookup he with
              | some sc, some sa, some sb =>
                let checkAB (a b rem2 : Nat) : Bool :=
                  let t2 := Nat.mul s2 b
                  if Nat.ble rem2 t2 then false
                  else
                    let w := Nat.sub rem2 t2
                    if Nat.ble (Nat.add h 1) w then false
                    else if inLiftBool vt 10 h d a w then inLiftBool vt 10 h e b w else false
                let checkA (c a rem1 : Nat) : Bool :=
                  let t1 := Nat.mul s1 a
                  if Nat.ble rem1 t1 then false
                  else
                    let rem2 := Nat.sub rem1 t1
                    if Nat.ble (Nat.add maxB 1) rem2 then false
                    else if Nat.beq ze 1 then checkAB a c rem2
                    else sb.any fun b =>
                      if checkAB a b rem2 then inLiftBool vt 10 he ze c b else false
                sc.any fun c =>
                  let t3 := Nat.mul s3 c
                  if Nat.ble k t3 then false
                  else
                    let rem1 := Nat.sub k t3
                    if Nat.ble (Nat.add maxAB 1) rem1 then false
                    else if Nat.beq zd 1 then checkA c c rem1
                    else sa.any fun a =>
                      if inLiftBool vt 10 hd zd c a then checkA c a rem1 else false
              | _, _, _ => true) (divisorsOdd (Nat.gcd h (Nat.mul d e)))) ds) ds

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkSylowForK (vt : VTree) (n k p e : Nat) : Bool :=
  let x := Nat.pow p e
  let h := Nat.div n x
  if checkSylowSingleForK vt h x k then true
  else if Nat.beq e 2 then checkSylowDoubleForK vt h p k else false

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def isExpectedSurvivor (n : Nat) : Bool :=
  Nat.beq n 263169 || Nat.beq n 263655 || Nat.beq n 264627 || Nat.beq n 266625 ||
  Nat.beq n 268119 || Nat.beq n 269325 || Nat.beq n 273375 || Nat.beq n 299475

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkOrderWithFs (vt : VTree) (n : Nat) (fs : List (Nat × Nat)) : Bool :=
  let k := Nat.sub n 262144
  let isolatedFails := listAny (fun (p, e) =>
    if hasOutArrow fs n k p then false
    else if hasInArrow fs n k p e then false
    else if Nat.ble e 2 then true
    else Nat.ble (Nat.add (nbBound n p) 1) k) fs
  if isolatedFails then true
  else
    listAny (fun (p, e) =>
      if Nat.ble e 2 then
        if hasOutArrow fs n k p then false
        else !(checkSylowForK vt n k p e)
      else false) fs.reverse

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkOrder (vt : VTree) (n : Nat) : Bool :=
  if isExpectedSurvivor n then true
  else checkOrderWithFs vt n (factorOdd n)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkChunk (vt : VTree) (start count : Nat) : Bool :=
  match count with
  | 0 => true
  | c + 1 => match checkOrder vt (Nat.add start (Nat.mul 6 c)) with | true => checkChunk vt start c | false => false

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem checkSylowSingleForK_sound (M : SieveModel) {h x k d w c : ℕ}
    (hh_odd : Odd h) (hh_le : h ≤ 120408)
    (hd_gcd : d ∣ Nat.gcd h (x - 1))
    (hvc : M.Valid (h / d) c) (hlift : M.ValidLift h d c w)
    (hk_eq : k = w + (x - 1) / d * c) :
    checkSylowSingleForK vTable h x k = true := by
  have hd_h : d ∣ h := dvd_trans hd_gcd (Nat.gcd_dvd_left h _)
  have hh_pos : 1 ≤ h := pos_of_odd hh_odd
  have hgcd_odd : Odd (Nat.gcd h (x - 1)) := odd_of_dvd (Nat.gcd_dvd_left h _) hh_odd
  have hgcd_pos : 1 ≤ Nat.gcd h (x - 1) := pos_of_odd hgcd_odd
  have hgcd_le : Nat.gcd h (x - 1) ≤ 120408 := le_trans (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h _)) hh_le
  have hw_pos_le := M.valid_pos_le h w hh_odd (M.valid_lift_valid h d c w hh_odd hlift)
  have hc_pos_le := M.valid_pos_le (h / d) c (odd_div_of_dvd hd_h hh_odd) hvc
  unfold checkSylowSingleForK
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq]
  rw [listAny_iff]
  refine ⟨d, mem_divisorsOdd hgcd_odd hgcd_pos hgcd_le hd_gcd, ?_⟩
  have hmax : k ≤ h + (x - 1) / d * (h / d) := by
    rw [hk_eq]
    exact Nat.add_le_add hw_pos_le.2.1 (Nat.mul_le_mul_left _ hc_pos_le.2.1)
  have hmax_f : Nat.ble (h + (x - 1) / d * (h / d) + 1) k = false := by
    cases hb : Nat.ble (h + (x - 1) / d * (h / d) + 1) k
    · rfl
    · have := Nat.le_of_ble_eq_true hb; omega
  rw [hmax_f]; simp only [Bool.false_eq_true, ↓reduceIte]
  cases hlu : vTable.lookup (h / d) with
  | none => rfl
  | some sc =>
    have hcm : sc.mem c = true := vTable_sound M (h / d) sc hlu c hvc
    by_contra hfalse
    have hfalse' := Bool.eq_false_iff.mpr hfalse
    have hc_step := NSet.any_false_of_mem hfalse' hcm
    have hble_p : Nat.ble k ((x - 1) / d * c) = false := by
      cases hb : Nat.ble k ((x - 1) / d * c)
      · rfl
      · have := Nat.le_of_ble_eq_true hb; have := hw_pos_le.1; omega
    have hw_sub : k - (x - 1) / d * c = w := by omega
    have hble_w : Nat.ble (h + 1) w = false := by
      cases hb : Nat.ble (h + 1) w
      · rfl
      · have := Nat.le_of_ble_eq_true hb; have := hw_pos_le.2.1; omega
    rw [hble_p] at hc_step; simp only [Bool.false_eq_true, ↓reduceIte] at hc_step
    rw [hw_sub, hble_w] at hc_step; simp only [Bool.false_eq_true, ↓reduceIte] at hc_step
    have hinl : inLiftBool vTable 10 h d c w = true :=
      inLiftBool_sound M vTable 10 hh_odd hh_le hd_h (fun t' _ => vTable_sound M t') hlift
    rw [hinl] at hc_step; contradiction

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem checkSylowDoubleForK_sound (M : SieveModel) {h p k d e z w a b c : ℕ}
    (hh_odd : Odd h) (hh_le : h ≤ 120408)
    (hde : d ≤ e) (hd_gcd : d ∣ Nat.gcd h (p - 1)) (he_gcd : e ∣ Nat.gcd h (p - 1))
    (hdz : d ∣ z) (hez : e ∣ z) (hz_gcd : z ∣ Nat.gcd h (d * e))
    (hvc : M.Valid (h / z) c)
    (ha : M.ValidLift (h / d) (z / d) c a) (hb : M.ValidLift (h / e) (z / e) c b)
    (hwa : M.ValidLift h d a w) (hwb : M.ValidLift h e b w)
    (hk_eq : k = w + (p - 1) / d * a + (p - 1) / e * b + (p - 1) * (p - 1) / z * c) :
    checkSylowDoubleForK vTable h p k = true := by
  have hd_h : d ∣ h := dvd_trans hd_gcd (Nat.gcd_dvd_left h _)
  have he_h : e ∣ h := dvd_trans he_gcd (Nat.gcd_dvd_left h _)
  have hz_h : z ∣ h := dvd_trans hz_gcd (Nat.gcd_dvd_left h _)
  have hh_pos : 1 ≤ h := pos_of_odd hh_odd
  have hg1_odd : Odd (Nat.gcd h (p - 1)) := odd_of_dvd (Nat.gcd_dvd_left h _) hh_odd
  have hg1_pos : 1 ≤ Nat.gcd h (p - 1) := pos_of_odd hg1_odd
  have hg1_le : Nat.gcd h (p - 1) ≤ 120408 := le_trans (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h _)) hh_le
  have hgz_odd : Odd (Nat.gcd h (d * e)) := odd_of_dvd (Nat.gcd_dvd_left h _) hh_odd
  have hgz_pos : 1 ≤ Nat.gcd h (d * e) := pos_of_odd hgz_odd
  have hgz_le : Nat.gcd h (d * e) ≤ 120408 := le_trans (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h _)) hh_le
  have hhd_odd : Odd (h / d) := odd_div_of_dvd hd_h hh_odd
  have hhe_odd : Odd (h / e) := odd_div_of_dvd he_h hh_odd
  have hhz_odd : Odd (h / z) := odd_div_of_dvd hz_h hh_odd
  have hw_pl := M.valid_pos_le h w hh_odd (M.valid_lift_valid h d a w hh_odd hwa)
  have ha_pl := M.valid_pos_le (h / d) a hhd_odd (M.valid_lift_valid _ _ _ _ hhd_odd ha)
  have hb_pl := M.valid_pos_le (h / e) b hhe_odd (M.valid_lift_valid _ _ _ _ hhe_odd hb)
  have hc_pl := M.valid_pos_le (h / z) c hhz_odd hvc
  unfold checkSylowDoubleForK
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]
  rw [listAny_iff]
  refine ⟨d, mem_divisorsOdd hg1_odd hg1_pos hg1_le hd_gcd, ?_⟩
  rw [listAny_iff]
  refine ⟨e, mem_divisorsOdd hg1_odd hg1_pos hg1_le he_gcd, ?_⟩
  have hde_f : Nat.ble (e + 1) d = false := by
    cases h : Nat.ble (e + 1) d
    · rfl
    · have := Nat.le_of_ble_eq_true h; omega
  rw [hde_f]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [listAny_iff]
  refine ⟨z, mem_divisorsOdd hgz_odd hgz_pos hgz_le hz_gcd, ?_⟩
  have hzd0 : Nat.beq (z % d) 0 = true := by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdz
  have hze0 : Nat.beq (z % e) 0 = true := by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hez
  rw [hzd0, hze0]
  simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  set s1 := (p - 1) / d
  set s2 := (p - 1) / e
  set s3 := (p - 1) * (p - 1) / z
  set maxB := h + s2 * (h / e)
  set maxAB := maxB + s1 * (h / d)
  set maxAll := maxAB + s3 * (h / z)
  have hle_B : w + s2 * b ≤ maxB := Nat.add_le_add hw_pl.2.1 (Nat.mul_le_mul_left _ hb_pl.2.1)
  have hle_AB : w + s1 * a + s2 * b ≤ maxAB := by
    have := Nat.mul_le_mul_left s1 ha_pl.2.1; omega
  have hle_All : k ≤ maxAll := by
    have := Nat.mul_le_mul_left s3 hc_pl.2.1; omega
  have hmaxAll_f : Nat.ble (maxAll + 1) k = false := by
    cases h : Nat.ble (maxAll + 1) k
    · rfl
    · have := Nat.le_of_ble_eq_true h; omega
  rw [hmaxAll_f]; simp only [Bool.false_eq_true, ↓reduceIte]
  cases hlu_z : vTable.lookup (h / z) with
  | none => rfl
  | some sc =>
    cases hlu_d : vTable.lookup (h / d) with
    | none => rfl
    | some sa =>
      cases hlu_e : vTable.lookup (h / e) with
      | none => rfl
      | some sb =>
        have hcm : sc.mem c = true := vTable_sound M (h / z) sc hlu_z c hvc
        have ham : sa.mem a = true := vTable_sound M (h / d) sa hlu_d a (M.valid_lift_valid _ _ _ _ hhd_odd ha)
        have hbm : sb.mem b = true := vTable_sound M (h / e) sb hlu_e b (M.valid_lift_valid _ _ _ _ hhe_odd hb)
        have hin_a : inLiftBool vTable 10 (h / d) (z / d) c a = true :=
          inLiftBool_sound M vTable 10 hhd_odd (le_trans (Nat.div_le_self h d) hh_le)
            (Nat.div_dvd_div hdz hz_h) (fun t' _ => vTable_sound M t') ha
        have hin_b : inLiftBool vTable 10 (h / e) (z / e) c b = true :=
          inLiftBool_sound M vTable 10 hhe_odd (le_trans (Nat.div_le_self h e) hh_le)
            (Nat.div_dvd_div hez hz_h) (fun t' _ => vTable_sound M t') hb
        have hin_wa : inLiftBool vTable 10 h d a w = true :=
          inLiftBool_sound M vTable 10 hh_odd hh_le hd_h (fun t' _ => vTable_sound M t') hwa
        have hin_wb : inLiftBool vTable 10 h e b w = true :=
          inLiftBool_sound M vTable 10 hh_odd hh_le he_h (fun t' _ => vTable_sound M t') hwb
        have hrem1 : k - s3 * c = w + s1 * a + s2 * b := by omega
        have hcheckAB : (if Nat.ble (w + s2 * b) (s2 * b) then false
            else
              let w' := (w + s2 * b) - s2 * b
              if Nat.ble (h + 1) w' then false
              else if inLiftBool vTable 10 h d a w' then inLiftBool vTable 10 h e b w' else false) = true := by
          have h1 : Nat.ble (w + s2 * b) (s2 * b) = false := by
            cases hb' : Nat.ble (w + s2 * b) (s2 * b)
            · rfl
            · have := Nat.le_of_ble_eq_true hb'; have := hw_pl.1; omega
          have h2 : w + s2 * b - s2 * b = w := by omega
          have h3 : Nat.ble (h + 1) w = false := by
            cases hb' : Nat.ble (h + 1) w
            · rfl
            · have := Nat.le_of_ble_eq_true hb'; have := hw_pl.2.1; omega
          simp [h1, h2, h3, hin_wa, hin_wb]
        have hcheckA : (if Nat.ble (w + s1 * a + s2 * b) (s1 * a) then false
            else
              let rem2 := (w + s1 * a + s2 * b) - s1 * a
              if Nat.ble (maxB + 1) rem2 then false
              else if Nat.beq (z / e) 1 then
                (if Nat.ble rem2 (s2 * c) then false
                else
                  let w' := rem2 - s2 * c
                  if Nat.ble (h + 1) w' then false
                  else if inLiftBool vTable 10 h d a w' then inLiftBool vTable 10 h e c w' else false)
              else sb.any fun b' =>
                if (if Nat.ble rem2 (s2 * b') then false
                    else
                      let w' := rem2 - s2 * b'
                      if Nat.ble (h + 1) w' then false
                      else if inLiftBool vTable 10 h d a w' then inLiftBool vTable 10 h e b' w' else false)
                then inLiftBool vTable 10 (h / e) (z / e) c b' else false) = true := by
          have h1 : Nat.ble (w + s1 * a + s2 * b) (s1 * a) = false := by
            cases hb' : Nat.ble (w + s1 * a + s2 * b) (s1 * a)
            · rfl
            · have := Nat.le_of_ble_eq_true hb'; have := hw_pl.1; omega
          have h2 : w + s1 * a + s2 * b - s1 * a = w + s2 * b := by omega
          have h3 : Nat.ble (maxB + 1) (w + s2 * b) = false := by
            cases hb' : Nat.ble (maxB + 1) (w + s2 * b)
            · rfl
            · have := Nat.le_of_ble_eq_true hb'; omega
          simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
          by_cases hze1 : z / e = 1
          · have hze1b : Nat.beq (z / e) 1 = true := by rw [Nat.beq_eq]; exact hze1
            rw [hze1b]; simp only [↓reduceIte]
            rw [hze1] at hb
            have hbc : b = c := M.valid_lift_one (h / e) c b hb
            subst hbc; exact hcheckAB
          · have hze1f : Nat.beq (z / e) 1 = false := by
              cases hb' : Nat.beq (z / e) 1
              · rfl
              · exact absurd (Nat.eq_of_beq_eq_true hb') hze1
            rw [hze1f]; simp only [Bool.false_eq_true, ↓reduceIte]
            by_contra hfalse
            have hfalse' := Bool.eq_false_iff.mpr hfalse
            have hb_step := NSet.any_false_of_mem hfalse' hbm
            rw [hcheckAB, hin_b] at hb_step; simp at hb_step
        by_contra hfalse
        have hfalse' := Bool.eq_false_iff.mpr hfalse
        have hc_step := NSet.any_false_of_mem hfalse' hcm
        have h1 : Nat.ble k (s3 * c) = false := by
          cases hb' : Nat.ble k (s3 * c)
          · rfl
          · have := Nat.le_of_ble_eq_true hb'; have := hw_pl.1; omega
        have h3 : Nat.ble (maxAB + 1) (w + s1 * a + s2 * b) = false := by
          cases hb' : Nat.ble (maxAB + 1) (w + s1 * a + s2 * b)
          · rfl
          · have := Nat.le_of_ble_eq_true hb'; omega
        rw [h1] at hc_step; simp only [Bool.false_eq_true, ↓reduceIte] at hc_step
        rw [hrem1, h3] at hc_step; simp only [Bool.false_eq_true, ↓reduceIte] at hc_step
        by_cases hzd1 : z / d = 1
        · have hzd1b : Nat.beq (z / d) 1 = true := by rw [Nat.beq_eq]; exact hzd1
          rw [hzd1b] at hc_step; simp only [↓reduceIte] at hc_step
          rw [hzd1] at ha
          have hac : a = c := M.valid_lift_one (h / d) c a ha
          subst hac
          rw [hcheckA] at hc_step; contradiction
        · have hzd1f : Nat.beq (z / d) 1 = false := by
            cases hb' : Nat.beq (z / d) 1
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true hb') hzd1
          rw [hzd1f] at hc_step; simp only [Bool.false_eq_true, ↓reduceIte] at hc_step
          have ha_step := NSet.any_false_of_mem hc_step ham
          rw [hin_a] at ha_step; simp only [↓reduceIte] at ha_step
          rw [hcheckA] at ha_step; contradiction

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem checkOrderWithFs_sound (M : SieveModel) {n : ℕ} {fs : List (ℕ × ℕ)}
    (hodd : Odd n) (hn1 : 262144 < n) (hn2 : n ≤ 361224)
    (hcop : Nat.Coprime n (n - 262144)) (hfs : IsFactorization n fs)
    (hv : M.Valid n (n - 262144))
    (hchk : checkOrderWithFs vTable n fs = true) : False := by
  set k := n - 262144
  have hn0 : n ≠ 0 := by omega
  unfold checkOrderWithFs at hchk
  dsimp only at hchk
  have hsubk : Nat.sub n 262144 = k := rfl
  rw [hsubk] at hchk
  cases hiso : listAny (fun (p, e) =>
      if hasOutArrow fs n k p then false
      else if hasInArrow fs n k p e then false
      else if Nat.ble e 2 then true
      else Nat.ble (Nat.add (nbBound n p) 1) k) fs
  · rw [hiso] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    obtain ⟨⟨p, e⟩, hmem_rev, hstep⟩ := listAny_iff.mp hchk
    have hmem : (p, e) ∈ fs := List.mem_reverse.mp hmem_rev
    obtain ⟨hp, he1, hfac⟩ := hfs.1 (p, e) hmem
    dsimp only at he1 hfac
    have hpt : p ∣ n := Nat.dvd_of_factorization_pos (by omega)
    dsimp only at hstep
    have he2_b : Nat.ble e 2 = true := by
      cases hb : Nat.ble e 2
      · rw [hb] at hstep; simp at hstep
      · rfl
    have he2 : e ≤ 2 := Nat.le_of_ble_eq_true he2_b
    rw [he2_b] at hstep; simp only [↓reduceIte] at hstep
    have hout_f : hasOutArrow fs n k p = false := by
      cases hb : hasOutArrow fs n k p
      · rfl
      · rw [hb] at hstep; simp at hstep
    rw [hout_f] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    have hcs_f : checkSylowForK vTable n k p e = false := by
      cases hb : checkSylowForK vTable n k p e
      · rfl
      · rw [hb] at hstep; simp at hstep
    have hno := hasOutArrow_false_spec hn0 hfs hout_f
    have hsylow := M.valid_sylow n k p hodd hv hp hpt (by omega) hno
    rw [hfac] at hsylow
    have hp3 : 3 ≤ p := by
      have hpo : Odd p := odd_of_dvd hpt hodd
      have := hp.two_le; rw [Nat.odd_iff] at hpo; omega
    have hpe3 : 3 ≤ p ^ e := le_trans hp3 (Nat.le_self_pow (by omega) p)
    have hh_dvd : p ^ e ∣ n := by rw [← hfac]; exact Nat.ordProj_dvd n p
    have hh_odd : Odd (n / p ^ e) := odd_div_of_dvd hh_dvd hodd
    have hh_le : n / p ^ e ≤ 120408 := by
      have hdiv3 : n / p ^ e ≤ n / 3 := Nat.div_le_div_left hpe3 (by omega)
      omega
    change (if checkSylowSingleForK vTable (n / p ^ e) (p ^ e) k then true
      else if Nat.beq e 2 then checkSylowDoubleForK vTable (n / p ^ e) p k else false) = false at hcs_f
    rcases hsylow with ⟨d, w, c, hd_gcd, hvc, hlift, hk_eq⟩ | ⟨he2_eq, d, e', z, w, a, b, c, hde, hd_gcd, he_gcd, hdz, hez, hz_gcd, hvc, ha, hb, hwa, hwb, hk_eq⟩
    · have ht := checkSylowSingleForK_sound M hh_odd hh_le hd_gcd hvc hlift hk_eq
      rw [ht] at hcs_f; simp at hcs_f
    · have ht := checkSylowDoubleForK_sound M hh_odd hh_le hde hd_gcd he_gcd hdz hez hz_gcd hvc ha hb hwa hwb hk_eq
      have he2b : Nat.beq e 2 = true := by rw [Nat.beq_eq]; exact he2_eq
      rw [he2b, ht] at hcs_f; simp at hcs_f
  · obtain ⟨⟨p, e⟩, hmem, hstep⟩ := listAny_iff.mp hiso
    obtain ⟨hp, he1, hfac⟩ := hfs.1 (p, e) hmem
    dsimp only at he1 hfac
    have hpt : p ∣ n := Nat.dvd_of_factorization_pos (by omega)
    dsimp only at hstep
    have hout_f : hasOutArrow fs n k p = false := by
      cases hb : hasOutArrow fs n k p
      · rfl
      · rw [hb] at hstep; simp at hstep
    rw [hout_f] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    have hin_f : hasInArrow fs n k p e = false := by
      cases hb : hasInArrow fs n k p e
      · rfl
      · rw [hb] at hstep; simp at hstep
    rw [hin_f] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    have hiso_res := M.valid_isolated n k p hodd hv hcop hp hpt
      (hasOutArrow_false_spec hn0 hfs hout_f)
      (hasInArrow_false_spec hn0 hfs hmem hin_f)
    rw [hfac] at hiso_res
    by_cases he2 : Nat.ble e 2 = true
    · have := Nat.le_of_ble_eq_true he2; omega
    · have he2f : Nat.ble e 2 = false := by
        cases h : Nat.ble e 2
        · rfl
        · exact absurd h he2
      rw [he2f] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      have hgt : nbBound n p + 1 ≤ k := Nat.le_of_ble_eq_true hstep
      rw [nbBound_eq] at hgt
      omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem checkChunk_sound (vt : VTree) (start : ℕ) :
    ∀ count, checkChunk vt start count = true →
    ∀ c < count, checkOrder vt (start + 6 * c) = true
  | 0, _, _, hc => by omega
  | count + 1, h, c, hc => by
    simp only [checkChunk, nat_add_eq, nat_mul_eq] at h
    cases ho : checkOrder vt (start + 6 * count)
    · simp only [ho] at h; contradiction
    · simp only [ho] at h
      by_cases hcc : c = count
      · subst hcc; exact ho
      · exact checkChunk_sound vt start count h c (by omega)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem sieveChunk_0 : checkChunk vTable 262149 400 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem sieveChunk_1 : checkChunk vTable 264549 400 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem sieveChunk_2 : checkChunk vTable 266949 400 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem sieveChunk_3 : checkChunk vTable 269349 400 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem sieveChunk_4 : checkChunk vTable 271749 400 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem sieveChunk_5 : checkChunk vTable 274149 400 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem sieveChunk_6 : checkChunk vTable 276549 400 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem sieveChunk_7 : checkChunk vTable 278949 400 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem sieveChunk_8 : checkChunk vTable 281349 400 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem sieveChunk_9 : checkChunk vTable 283749 400 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem sieveChunk_10 : checkChunk vTable 286149 400 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem sieveChunk_11 : checkChunk vTable 288549 400 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem sieveChunk_12 : checkChunk vTable 290949 400 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem sieveChunk_13 : checkChunk vTable 293349 400 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem sieveChunk_14 : checkChunk vTable 295749 400 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem sieveChunk_15 : checkChunk vTable 298149 309 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem excluded_below_300000 (M : SieveModel) {n : ℕ}
    (hn1 : 262144 < n) (hn2 : n < 300000) (hn6 : n % 6 = 3)
    (hcop : Nat.Coprime n (n - 262144)) (hv : M.Valid n (n - 262144)) :
    n ∈ ([263169, 263655, 264627, 266625, 268119, 269325, 273375, 299475] : List ℕ) := by
  have hc_def : ∃ c < 6309, n = 262149 + 6 * c := ⟨(n - 262149) / 6, by omega, by omega⟩
  rcases hc_def with ⟨c, hc, hn_eq⟩
  have hchk : checkOrder vTable n = true :=
    if h0 : c < 400 then by
      have hok := checkChunk_sound vTable 262149 400 sieveChunk_0 (c - 0) (by omega)
      have heq : 262149 + 6 * (c - 0) = n := by omega
      rwa [heq] at hok
    else     if h1 : c < 800 then by
      have hok := checkChunk_sound vTable 264549 400 sieveChunk_1 (c - 400) (by omega)
      have heq : 264549 + 6 * (c - 400) = n := by omega
      rwa [heq] at hok
    else     if h2 : c < 1200 then by
      have hok := checkChunk_sound vTable 266949 400 sieveChunk_2 (c - 800) (by omega)
      have heq : 266949 + 6 * (c - 800) = n := by omega
      rwa [heq] at hok
    else     if h3 : c < 1600 then by
      have hok := checkChunk_sound vTable 269349 400 sieveChunk_3 (c - 1200) (by omega)
      have heq : 269349 + 6 * (c - 1200) = n := by omega
      rwa [heq] at hok
    else     if h4 : c < 2000 then by
      have hok := checkChunk_sound vTable 271749 400 sieveChunk_4 (c - 1600) (by omega)
      have heq : 271749 + 6 * (c - 1600) = n := by omega
      rwa [heq] at hok
    else     if h5 : c < 2400 then by
      have hok := checkChunk_sound vTable 274149 400 sieveChunk_5 (c - 2000) (by omega)
      have heq : 274149 + 6 * (c - 2000) = n := by omega
      rwa [heq] at hok
    else     if h6 : c < 2800 then by
      have hok := checkChunk_sound vTable 276549 400 sieveChunk_6 (c - 2400) (by omega)
      have heq : 276549 + 6 * (c - 2400) = n := by omega
      rwa [heq] at hok
    else     if h7 : c < 3200 then by
      have hok := checkChunk_sound vTable 278949 400 sieveChunk_7 (c - 2800) (by omega)
      have heq : 278949 + 6 * (c - 2800) = n := by omega
      rwa [heq] at hok
    else     if h8 : c < 3600 then by
      have hok := checkChunk_sound vTable 281349 400 sieveChunk_8 (c - 3200) (by omega)
      have heq : 281349 + 6 * (c - 3200) = n := by omega
      rwa [heq] at hok
    else     if h9 : c < 4000 then by
      have hok := checkChunk_sound vTable 283749 400 sieveChunk_9 (c - 3600) (by omega)
      have heq : 283749 + 6 * (c - 3600) = n := by omega
      rwa [heq] at hok
    else     if h10 : c < 4400 then by
      have hok := checkChunk_sound vTable 286149 400 sieveChunk_10 (c - 4000) (by omega)
      have heq : 286149 + 6 * (c - 4000) = n := by omega
      rwa [heq] at hok
    else     if h11 : c < 4800 then by
      have hok := checkChunk_sound vTable 288549 400 sieveChunk_11 (c - 4400) (by omega)
      have heq : 288549 + 6 * (c - 4400) = n := by omega
      rwa [heq] at hok
    else     if h12 : c < 5200 then by
      have hok := checkChunk_sound vTable 290949 400 sieveChunk_12 (c - 4800) (by omega)
      have heq : 290949 + 6 * (c - 4800) = n := by omega
      rwa [heq] at hok
    else     if h13 : c < 5600 then by
      have hok := checkChunk_sound vTable 293349 400 sieveChunk_13 (c - 5200) (by omega)
      have heq : 293349 + 6 * (c - 5200) = n := by omega
      rwa [heq] at hok
    else     if h14 : c < 6000 then by
      have hok := checkChunk_sound vTable 295749 400 sieveChunk_14 (c - 5600) (by omega)
      have heq : 295749 + 6 * (c - 5600) = n := by omega
      rwa [heq] at hok
    else     if h15 : c < 6309 then by
      have hok := checkChunk_sound vTable 298149 309 sieveChunk_15 (c - 6000) (by omega)
      have heq : 298149 + 6 * (c - 6000) = n := by omega
      rwa [heq] at hok
    else by omega
  simp only [checkOrder] at hchk
  cases hsurv : isExpectedSurvivor n
  · rw [hsurv] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hodd : Odd n := by rw [Nat.odd_iff]; omega
    have h3 : 3 ∣ n := by omega
    have hfs := factorOdd_spec hodd (by omega) (Or.inr ⟨h3, by omega⟩)
    exact False.elim (checkOrderWithFs_sound M hodd hn1 (by omega) hcop hfs hv hchk)
  · simp only [isExpectedSurvivor, Bool.or_eq_true, Nat.beq_eq] at hsurv
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    tauto


end Kourovka2052
end
