# Seven-harmonic verification and replication

For the sum of the first seven equal-amplitude sine harmonics divided by $\sqrt{14}$, the minimum absolute peak is $m/\sqrt{14}$, approximately **0.7054107190**, and the minimum crest factor is $2m/\sqrt{14}$, approximately **1.4108214379**. The unscaled peak $m$, approximately **2.639405227348**, is the last coordinate of the unique real root of the contact system in the explicit open rational box in the [README](../../README.md). The minima are attained. The four minimizing relative phase vectors are described there as well.

## What Lean checks

- The signal is periodic with period one. Its absolute peak on $[0,1]$ is attained, and its RMS is $1/2$ for every real phase vector.
- `CFM.Seven.caseA` proves existence and uniqueness of the zero in the open box, membership in the tighter rational box, and feasibility of the candidate at all times. It identifies the optimum over all phases and gives the equality condition as the two-sign orbit of the root's relative phase pairs.
- `CFM.Seven.optimal_decimals` proves the strict intervals $(0.7054107189,0.7054107191)$ for the normalized peak and $(1.4108214378,1.4108214380)$ for the crest factor. The tight box in `caseA` certifies the approximation of $m$.

The proof checks a rational phase cover to bound the peak outside the local region. A contraction supplies a unique nearby contact point. Bounds near the contacts and across a time partition prove feasibility. Weighted contact inequalities give local optimality and the equality condition. The polynomial chart changes and symmetries transfer these conclusions to the original phases. Lean checks the embedded cover and rational tables using kernel reduction.

## Replay

Run `bash verify.sh` from the repository root. For a machine with a populated pinned dependency directory and Mathlib cache, `bash verify.sh --offline` uses those installed dependencies. The verifier checks all dependency revisions in `lake-manifest.json` and compares the two elaborated statements and transitive axiom lists to `verification/result.json`. Each declaration must use exactly `Classical.choice`, `Quot.sound`, and `propext`.

The complete proof and all embedded certificates are in [Main.lean](Main.lean). The submitted source is preserved byte for byte with SHA-256 `d0fe2239b57cd3e49e536ce67d09634ca1e088a17be4236845686b2dfeb84d21`. The proof replay starts from these embedded certificates and requires no numerical search or certificate generators.
