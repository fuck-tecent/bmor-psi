# 中间命题结案稿：GRH 与 Elliott–Halberstam 猜想下的 Linnik–Goldbach $K = 3$ 定理（5/5 社区端到端 Lean 4.36.0 全闭环）

**提交者**　[Visio-Vanitas](https://github.com/Visio-Vanitas) · **社区证明贡献者**　`moonriselin`、`shiji-zuo`、`kronos-00`、`laoshucike` · [独立发布仓库快照（`fd88107`）](https://github.com/Visio-Vanitas/linnik-goldbach-k3-grh-eh/tree/fd881078060b8813d124fba223c2d093e335895e) · [复核与收录指南](README.md)

**定位与诚实边界。** 本结案稿在 **Dirichlet $L$ 函数广义黎曼猜想（GRH）** 与 **Elliott–Halberstam 猜想（EH）** 下，证明了每个充分大的偶数 $N$ 都可表示为两个素数与**恰好三个 $2$ 的幂**之和，并给出一致定量下界 $r_3(N, \ell(N)) \ge \frac{3}{100} N \ell(N)^3$（对全部模 $3$ 余类一致）。该结果将 Johnston–Trudgian（`arXiv:2605.17825v2`，Theorem 3 & Table 1）在 EH 下的条件纪录 $K = 4$ 推进至 **$K = 3$**（原框架即使叠加 GRH 仍要求素数差筛法常数 $C_1 \le 3.613$，无法触达 EH 常数 $C_1 = 4$）。在形式化层面，本路线（`route_id: linnik-k3-grh-eh`）全部 **5 / 5 项任务（`81` 个 Lean 文件 / `42,789` 行）** 已在本仓库 `CGandGameEngineLearner/goldbach-proofs` `main` 上独立通过权威内核核验与合并（`uses_grh = false`，GRH 与 EH 均作为显式 Mathlib `Prop` 假设传入，零 `sorry`，零自定义公理），并在独立发布仓库 [Visio-Vanitas/linnik-goldbach-k3-grh-eh](https://github.com/Visio-Vanitas/linnik-goldbach-k3-grh-eh) 中完成了全部 **92 / 92** 模块（`57,246` 行）的本地 Lean `v4.36.0` 编译与 `#print axioms` 审计。无条件（不假设 EH）的 $K = 3$ 与强哥德巴赫（`1+1`）依然开放。

---

## 1. 主定理与条件假设

设 $\ell(N) := \lfloor \log_2(N / (16\log^2 N)) \rfloor$，定义有序对数加权计数
$$r_3(N, \ell) := \sum_{\nu_1, \nu_2, \nu_3 = 1}^{\ell} \sum_{\substack{p_1 + p_2 = N - 2^{\nu_1} - 2^{\nu_2} - 2^{\nu_3} \\ p_1, p_2 \text{ prime}}} (\log p_1)(\log p_2).$$

- **主定理（`Conjectures.Goldbach.LinnikK3ThreePowersGrhEh`）**：假设 Dirichlet GRH 与 Elliott–Halberstam 猜想成立，则存在 $N_0 \in \mathbb{N}$ 使得对一切偶数 $N \ge N_0$：
  $$r_3\bigl(N, \ell(N)\bigr) \ge \frac{3}{100}\, N \ell(N)^3.$$
  特别地，每个充分大的偶数 $N$ 均可表示为 $N = p_1 + p_2 + 2^{\nu_1} + 2^{\nu_2} + 2^{\nu_3}$（$p_1, p_2$ 为素数，$\nu_1, \nu_2, \nu_3 \ge 1$）。
- **与 `grh-lean` 的关系（纯 `EH ⇒ K = 3` 已合并 `main`）**：基础 5/5 闭环模块全部保持 GRH 与 EH 为显式 Mathlib `Prop` 前提（`uses_grh = false`），以维持零公理透明度；在此之上，我们已通过独立任务 [`L-goldbach-linnik-k3-eh-only`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-linnik-k3-eh-only)（模块 `Conjectures.Goldbach.LinnikK3EhOnly`，`main` 提交 `8c866f3cb9`，33 文件 / `15,653` 行，洁净室 Leck/Lean `v4.36.0` `248s` 验收通过）调用本仓库固定依赖的 `grh-lean`（`Main.LFunction_eq_zero_re`）消去显式 GRH 假设，在 `main` 上直接落盘了**仅条件于 EH 的 $K = 3$ 推论**。

---

## 2. 证明架构与五大简化

用 EH 提供的 Selberg 素数差筛常数 $C_1 = 4 + \varepsilon$ 替换 Bombieri–Vinogradov 的 $C_1 = 8$（或 Lichtman 2023 的 $C_1 = 6.7814$），使中心化配对误差能量的非对角因子 $(C_1 - 2)/2$ 从 $3$ 骤降至 $1$。结合衰减指数 $a = \frac{67}{200} > \frac{1}{3}$ 的循环窗口 Fejér–Heath-Brown（4 阶）外部集能量估计，解锁了五项架构简化：

1. **零减项（单单项式 $z(\alpha)^3$）**：直接对非负权计数 $R_3(N, \ell)$ 做双线性展开 $R_3 = S_{gg} + 2 S_{fg} + S_{ff}$，无需扣除 $r_2$ 或 $r_1$。
2. **四除数纯正性下界**：利用 $R_3$ 逐项非负性，仅保留奇异级数 $\mathfrak{S}(M) = 2 C_0 \sum'_{d \mid M} h(d)$ 中 $d \in \{1, 3, 5, 7\}$ 四项，得全偶数一致下界 $\frac{961}{720} C_0 > 0.88105$（零四阶矩常数 $A(2)$，零 $N \bmod 3$ 分情形，已在 `LinnikK3/DivisorLowerBound.lean` 无公理 `decide` 核验）。
3. **无加权素数与 13 角度一维证书**：无需模 3 素数加权与指数奇偶拆分；仅用 $N = 512$ 格点上的 $13$ 个周期 1 倍增 Collatz–Wielandt 见证（精确 `Fraction` 有理数，已在 `LinnikK3/CWCertData.lean` `decide +kernel` 核验全部 $13 \times 512 = 6{,}656$ 条不等式）即可认证外接圆半径 $H_0 = \frac{59}{100}$ 的正 $24$ 边形在速率 $a = \frac{67}{200}$ 下的测度界（最弱角度 $\gamma \ge 0.341343$），扩张半径 $(1 + 10^{-4}) H_0 < \frac{5901}{10000}$。
4. **零外部四阶矩仓库依赖**：在截断 $R_2 = \lfloor (N/2)^{4999/10000} \rfloor$ 处直接由 GRH + EH 收口，不依赖外部 `TwoFifths` 仓库。
5. **可松弛的分布水平**：裸四除数证明对任意 $C_1 < 4.075$（即 $\theta_0 > 0.982$）均有效；引入单次移位 $D^{(3)}(\alpha) = z(\alpha) - \frac{1}{10}$ 并显式展开前 $10$ 个奇无平方原子后，阈值可进一步放宽至 $C_1 < 4.282$（$\theta_0 > 0.934$）。

---

## 3. 五任务端到端形式化链路（均已合并本仓库 `main`）

| # | 任务 ID | 本仓库 `main` 证明模块 | 贡献者 | 上游提交 SHA | 行数 |
|---|---|---|---|---|---:|
| 1 | [`L-goldbach-linnik-k3-eh-pair-sieve`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-linnik-k3-eh-pair-sieve) | `Conjectures.Goldbach.LinnikK3EhPairSieve` | `moonriselin` | `fc6f538bd8` | 1,951 |
| 2 | [`L-goldbach-linnik-k3-cw-polytope-measure`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-linnik-k3-cw-polytope-measure) | `Conjectures.Goldbach.LinnikK3CwPolytopeMeasure` | `shiji-zuo` | `24cbb2ed96` | 1,151 |
| 3 | [`L-goldbach-linnik-k3-grh-outside-l2-mass`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-linnik-k3-grh-outside-l2-mass) | `Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass`（32 文件） | `kronos-00` | `09cbd25205` | 14,800 |
| 4 | [`L-goldbach-linnik-k3-grh-model-and-pair-energy`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-linnik-k3-grh-model-and-pair-energy) | `Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy`（14 文件） | `laoshucike` | `975dfd9a29` | 9,239 |
| 5 | [`L-goldbach-linnik-k3-three-powers-grh-eh`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-linnik-k3-three-powers-grh-eh) | `Conjectures.Goldbach.LinnikK3ThreePowersGrhEh`（33 文件） | `shiji-zuo` | `a91cbd5946` | 15,648 |
| 推论 | [`L-goldbach-linnik-k3-eh-only`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-linnik-k3-eh-only) | `Conjectures.Goldbach.LinnikK3EhOnly`（33 文件，`grh-lean` 消 GRH） | `Visio-Vanitas` | `8c866f3cb9` | 15,653 |
