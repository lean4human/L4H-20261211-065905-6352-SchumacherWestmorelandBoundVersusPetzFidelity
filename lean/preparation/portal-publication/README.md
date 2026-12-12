# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Schumacher–Westmoreland fidelity bound versus Petz fidelity

## Original statement

    Can one inequality order the Schumacher–Westmoreland logarithmic lower bound and the exact logarithmic entanglement fidelity of the ordinary Petz decoder for every one-shot entanglement transmission instance?
    
    For the complementary output state $\omega_{RE}$ defined below, set
    $$
    S(\omega)=\widetilde D_{1/2}(\omega_{RE}\Vert\omega_R\otimes\omega_E),
    \qquad
    P(\omega)=\inf_{\tau_E\in\mathcal S(E)} D_{1/2}(\omega_{RE}\Vert\omega_R\otimes\tau_E).
    $$
    The two logarithmic quantities in Question Two are respectively $-S(\omega)$ and $-P(\omega)$. Establish the two strict directions reported numerically by Burri: exhibit one admissible instance with $S(\omega)>P(\omega)$ and another admissible instance with $S(\omega)<P(\omega)$. The two instances may use different dimensions, states and channels.

## Source or original work

    Laura Burri, Entanglement fidelity of Petz decoder for one-shot entanglement transmission, first arXiv version, 24 February 2025. Section Three, subsection C, Question Two, page eight. The numerical answer is on page nine and is discussed in Section Four on page ten.

## Definitions and assumptions

    All systems are finite-dimensional complex Hilbert spaces. Let $\rho_A$ be any density operator and $\mathcal N_{A\to B}$ any completely positive trace-preserving map. Let $\lvert\psi\rangle_{RA}$ be a purification of $\rho_A$, and let $\mathcal N^c_{A\to E}$ be a complementary channel obtained from a Stinespring isometry of $\mathcal N_{A\to B}$. Write $\omega_{RE}=(\operatorname{id}_R\otimes\mathcal N^c_{A\to E})(\lvert\psi\rangle\langle\psi\rvert_{RA})$ and let $\omega_R$ and $\omega_E$ be its marginals. The infimum ranges over all density operators $\tau_E$ on $E$. No full-rank restriction applies.
    
    For density operators $X,Y$, use
    $$
    D_{1/2}(X\Vert Y)=-2\log_2\operatorname{tr}(X^{1/2}Y^{1/2}),
    \qquad
    \widetilde D_{1/2}(X\Vert Y)=-2\log_2\operatorname{tr}\bigl[(Y^{1/2}XY^{1/2})^{1/2}\bigr].
    $$
    Each divergence is $+\infty$ when its trace argument vanishes. All square roots are the positive semidefinite roots, including for singular operators.

## Source attribution

Authors: Laura Burri

Location: Section Three, subsection C, Question Two, page eight. The numerical answer is on page nine. The comparison is discussed in Section Four, page ten.

Laura Burri posed the question and reported numerical examples in both strict directions. Her Corollaries Two and Five identify the two logarithmic expressions used in the comparison.

Previous manuscript commit: `c4a8c352a1810224ec8728407329165a9b39c320`

## 中文题面

在所有单次纠缠传输实例上，Schumacher–Westmoreland 纠缠保真度的对数下界与普通 Petz 译码器的精确对数纠缠保真度是否存在统一的大小次序？

对下文定义的互补输出态 $\omega_{RE}$，令
$$
S(\omega)=\widetilde D_{1/2}(\omega_{RE}\Vert\omega_R\otimes\omega_E),
\qquad
P(\omega)=\inf_{\tau_E\in\mathcal S(E)} D_{1/2}(\omega_{RE}\Vert\omega_R\otimes\tau_E).
$$
第二问中的两个对数量依次为 $-S(\omega)$ 和 $-P(\omega)$。请严格证实 Burri 数值报告的两个方向：找到一个符合条件的实例使 $S(\omega)>P(\omega)$，再找到另一个符合条件的实例使 $S(\omega)<P(\omega)$。两个实例的维数、状态和信道均可以不同。
