# Exact Crest-Factor Minimization for Seven Equal-Amplitude Harmonics in Lean

For the normalized signal $u(t)=\frac{1}{\sqrt{14}}\sum_{j=1}^{7}\sin(2\pi jt+\phi_j)$, the minimum absolute peak over all real phases is exactly $m/\sqrt{14}$, approximately **0.7054107190**. The minimum crest factor is exactly $2m/\sqrt{14}$, approximately **1.4108214379**. The minimum is attained, and the RMS is $1/2$ (decimal $0.5$) for every phase vector. Here $m$, approximately **2.639405227348**, is the unscaled peak and the last coordinate of the unique root defined below.

## Exact value and minimizing phases

Let $q=(c_2,s_2,\ldots,c_7,s_7,z_1,z_2,w_3,w_4,w_5,z_6,z_7,m)$ be the unique real solution of the following polynomial system in the open box defined by the table. Each coordinate must lie strictly within $3/100000$ of its listed center. All centers are exact rationals.

| Coordinate | Center | Coordinate | Center |
| --- | ---: | --- | ---: |
| $c_2$ | 0.9558202647610 | $s_2$ | 0.2939517332360 |
| $c_3$ | −0.9990698967020 | $s_3$ | −0.04312008236200 |
| $c_4$ | −0.6404569458510 | $s_4$ | −0.7679940758310 |
| $c_5$ | −0.6095106208380 | $s_5$ | 0.7927779027480 |
| $c_6$ | −0.3730583968490 | $s_6$ | −0.9278078640220 |
| $c_7$ | −0.9943952262100 | $s_7$ | −0.1057266952610 |
| $z_1$ | 0.4017909097110 | $z_2$ | 0.8934319495990 |
| $w_3$ | 0.06179653440300 | $w_4$ | −0.2588557605480 |
| $w_5$ | −0.9153614648580 | $z_6$ | −0.4799261001050 |
| $z_7$ | −0.1577318842200 | $m$ | 2.639405227348 |

The system has six equations $c_j^2+s_j^2=1$ for $j=2,\ldots,7$. To define the remaining equations, put $(c_1,s_1)=(1,0)$. At a contact with coordinate $h$, take $D=1+h^2$, $V=2h$, and $U=1-h^2$ in a $z$ chart or $U=h^2-1$ in a $w$ chart. Define $A_j+iB_j=(U+iV)^j$ and

$$
Q=\sum_{j=1}^{7}(c_jB_j+s_jA_j)D^{7-j},\qquad
R=\sum_{j=1}^{7}j(c_jA_j-s_jB_j)D^{7-j}.
$$

At each of $(z_1,z_2,w_3,w_4,w_5,z_6,z_7)$ impose $Q=\sigma mD^7$ and $R=0$, using signs $(+,+,-,+,-,-,+)$ in order. Lean certifies that each coordinate of the root differs from its center by at most $10^{-10}$. It also certifies that each displayed approximation of the normalized peak and crest factor has absolute error less than $10^{-10}$.

For $j=2,\ldots,7$, let $\delta_j=\phi_j-j\phi_1$. Equality holds exactly when there are common signs $\varepsilon,\eta\in\{-1,1\}$ such that

$$
(\cos\delta_j,\sin\delta_j)=
\begin{cases}
(\varepsilon c_j,\varepsilon\eta s_j), & j\text{ even},\\
(c_j,\eta s_j), & j\text{ odd}.
\end{cases}
$$

These are four distinct relative phase vectors modulo $2\pi$. The signs encode signal reversal and time reversal combined with signal reversal. The first phase is arbitrary, corresponding to a shift of time.

The submitted verification records date the completed audit of this source to `2026-12-24T17:42:15+00:00` (UTC). A local replay confirmed both declarations at `2026-12-26T13:21:46+00:00` (UTC).

## Lean results

`CFM.Seven.caseA` proves the exact minimum, attainment, RMS, feasibility, and classification of all minimizing phases. `CFM.Seven.optimal_decimals` proves the two normalized decimal bounds. The full elaborated statements and transitive axiom lists are recorded in the [verification result](verification/result.json). Both use `Classical.choice`, `Quot.sound`, and `propext`.

```lean
CFM.Seven.caseA : ∃ q,
  CFM.Seven.InBox q ∧
    CFM.Seven.TightBox q ∧
      CFM.Seven.equations q = 0 ∧
        (∀ (r : CFM.Seven.Vec), CFM.Seven.InBox r ∧ CFM.Seven.equations r = 0 → r = q) ∧
          CFM.Seven.Feasible (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 8) (q 9) (q 10) (q 11) (q 19) ∧
            CFM.Seven.optimalPeak = q 19 / √14 ∧
              CFM.Seven.optimalCrestFactor = 2 * (q 19 / √14) ∧
                (∃ a b c d e f g, CFM.Seven.peak a b c d e f g = q 19 / √14) ∧
                  ∀ (a b c d e f g : ℝ),
                    (∃ t ∈ Set.Icc 0 1, |CFM.Seven.unitWave a b c d e f g t| = CFM.Seven.peak a b c d e f g) ∧
                      q 19 / √14 ≤ CFM.Seven.peak a b c d e f g ∧
                        (CFM.Seven.peak a b c d e f g = q 19 / √14 ↔
                            CFM.Seven.Orbit q (Real.cos (b - 2 * a)) (Real.sin (b - 2 * a)) (Real.cos (c - 3 * a))
                              (Real.sin (c - 3 * a)) (Real.cos (d - 4 * a)) (Real.sin (d - 4 * a))
                              (Real.cos (e - 5 * a)) (Real.sin (e - 5 * a)) (Real.cos (f - 6 * a))
                              (Real.sin (f - 6 * a)) (Real.cos (g - 7 * a)) (Real.sin (g - 7 * a))) ∧
                          CFM.Seven.rms a b c d e f g = 1 / 2 ∧
                            CFM.Seven.crestFactor a b c d e f g = 2 * CFM.Seven.peak a b c d e f g
```

```lean
CFM.Seven.optimal_decimals : (0.7054107189 < CFM.Seven.optimalPeak ∧ CFM.Seven.optimalPeak < 0.7054107191) ∧
  1.4108214378 < CFM.Seven.optimalCrestFactor ∧ CFM.Seven.optimalCrestFactor < 1.4108214380
```

## Reproduce

On Linux, install Git, Bash, Python 3.11 or later, and [Elan](https://lean-lang.org/install/manual/). Clone this repository, check out `proof-v1`, and run `bash verify.sh` from the repository root. Allow about 15 GB of disk and 12 GB of memory. The first run requires internet access to obtain the pinned Lean 4.37.1 toolchain, the Mathlib v4.37.1 dependencies, and the official Mathlib build cache.

The verifier checks the source checksums and dependency revisions, elaborates the proof with zero warnings, and compares both statements and transitive axiom lists with the recorded results. It writes logs and a commit-bound receipt under `verification-run/`. The [Lean source](Research/Claim/Main.lean) contains the exact rational certificates and checks them during elaboration. See the [replication notes](Research/Claim/REPLICATION.md) for the proof structure and offline replay.

## Citation and license

Use [CITATION.cff](CITATION.cff) for attribution and see [LICENSE](LICENSE) for Apache-2.0 terms. The Lean source credits Keaton Coletti and Pawel Kalczynski for the adapted six-harmonic lemmas. [Six-harmonic proof](https://github.com/csuf-dr-k/six-harmonic-crest-factor-lean/blob/a382e7170585f480e7d329bc18110cb73b0b74bb/MathResearch/CFM6/Proof.lean)
