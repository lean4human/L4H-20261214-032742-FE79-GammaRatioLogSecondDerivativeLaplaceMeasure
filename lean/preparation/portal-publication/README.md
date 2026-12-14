# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Explicit Laplace measure for the second logarithmic derivative of a gamma function ratio

## Original statement

    Define the gamma function ratio for $t>0$ by
    
    $$f(t)=\frac{\left(\prod_{i=1}^m\Gamma(1+\alpha_i t)\right)\left(\prod_{j=1}^n\Gamma(1+\beta_j t)\right)}{\left(\prod_{i=1}^m\prod_{j=1}^n\Gamma(1+\lambda_{ij}t)\right)^\rho}.$$
    
    For $a,s>0$, set $K_a(s)=s/(e^{s/a}-1)$. The proposed density on the positive half-line is
    
    $$w_\rho(s)=\sum_{i=1}^m K_{\alpha_i}(s)+\sum_{j=1}^n K_{\beta_j}(s)-\rho\sum_{i=1}^m\sum_{j=1}^n K_{\lambda_{ij}}(s).$$
    
    Prove that $w_\rho$ is measurable and nonnegative on $(0,\infty)$. Define the measure there by $d\sigma_\rho(s)=w_\rho(s)\,ds$. Prove that for every $t>0$ the Laplace integrand is integrable with respect to $\sigma_\rho$ and
    
    $$\frac{d^2}{dt^2}\log f(t)=\int_{(0,\infty)}e^{-ts}\,d\sigma_\rho(s).$$

## Source or original work

    Feng Qi, Wen-Hui Li, Shu-Bin Yu, Xin-Yu Du, and Bai-Ni Guo. A Ratio of Many Gamma Functions and Its Properties with Applications. First arXiv version, 2019. Printed page eight, Section Six, subsection One, First open problem.

## Definitions and assumptions

    Let $m,n$ be positive integers and let $\lambda=(\lambda_{ij})_{1\le i\le m,\,1\le j\le n}$ be a matrix with strictly positive real entries. Let $\rho\in\mathbb R$ satisfy $\rho\le 2$. Set $\alpha_i=\sum_{j=1}^n\lambda_{ij}$ and $\beta_j=\sum_{i=1}^m\lambda_{ij}$.
