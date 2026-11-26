# Exact Closed-Form Copy-Complexity Step Points, the Consecutive-Node Phase Boundary, and Sharpened Blaschke Duals in Local Quantum State Certification

**Author:** Lluis Eriksson  
**Certificate Schema:** `LOCAL-CERT-PHASE-1.0`  
**Target Reference:** Yimeng Cao & Ge Bai, *Sharp Transitions of Copy Complexity in Local Certification of Typical Pure States*, [arXiv:2611.34742v1](https://arxiv.org/abs/2611.34742) (25 Nov 2026).

## Main Results
1. **Theorem A (Universal Closed-Form Step Points & Exact Phase Boundary):** Proves $\gamma_r(d) \ge 2/((d+2)^{r+1} + d^{r+1})$ for all $r \ge 0, d > 0$ with equality **if and only if** $(d+2)^{r+1} - d^{r+1} \le 2(d+1)^{r+1}$, extending Proposition S33 of Cao & Bai from $r \le 2$ to all $r \in \mathbb{N}$, deriving $d_{\mathrm{crit}}(r) = (r+1)/\operatorname{arsinh}(1) - 1 - 1/(2\sqrt{2}) + O(1/r)$, and discovering the first $d = r+1$ integer jump at $r=9, d=10$ ($12^{10}-10^{10} > 2\cdot 11^{10}$).
2. **Theorem B (Exact Second-Regime Closed Form):** Derives $\gamma_r^{(2)}(d) = 2(r+1) / (2(d+1)^{r+2} + (r-d)(d+2)^{r+1} + (d+r+2)d^{r+1})$ on $\{1,\dots,r,r+2,\infty\}$ with an exact crossover identity at $d = d_{\mathrm{crit}}(r)$, recovering $\gamma_2(2)=1/35$ and $\gamma_3(2)=4/427$ and establishing new exact qudit step points including $\gamma_3(3)=1/337$, $\gamma_4(3)=5/6752$, $\gamma_6(6)=1/1{,}103{,}479$, and $\gamma_9(10)=10/359{,}352{,}988{,}499$.
3. **Theorem C (Sharpened Blaschke-Dual Constant):** Optimizes Cauchy--Schwarz weight $\lambda^* = (1-\alpha^2)/(1+\alpha^2)$ in Lemma S24, strictly sharpening Cao & Bai's Proposition S25 constant $D_d$ for every $d>0, s\ge 1$ ($>21.8\%$ asymptotic reduction across all $d\ge 2$).

## Verification & Reproduction
```bash
cd lean && lake build && cd ..
python src/local_cert_phase_verifier.py certificates
pytest -q
```

## Licenses
- Code, Lean 4 formalization, and JSON certificates: **MIT License** (`LICENSE`).
- Manuscript (`paper/main.tex`, `paper/main.pdf`) and figures: **CC-BY-4.0**.
