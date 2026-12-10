# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Van Dam–Gill–Grünwald Conjecture 5 on the statistical strength of two Bell singlets

## Original statement

    Alice and Bob share two copies of the Bell singlet $\lvert\psi^-\rangle=(\lvert01\rangle-\lvert10\rangle)/\sqrt2$. Each party has four measurement settings, with four outcomes per setting. Write $P^x_a$ and $R^y_b$ for their outcome projectors and $\lvert\Psi\rangle$ for the shared two-singlet state. The experiment has conditional probabilities
    $$
    Q_{xy}(a,b)=\langle\Psi\vert P^x_a\otimes R^y_b\vert\Psi\rangle.
    $$
    
    For a conditional behavior with finitely many settings and outcomes per party, let $\mu$ range over all probability distributions on pairs of deterministic local response functions $f$ and $g$. At settings $x,y$ the local model $P^\mu_{xy}$ gives outcome $(a,b)$ the total weight of the pairs with $f(x)=a$ and $g(y)=b$. Under the common setting law $\sigma=\alpha\otimes\beta$, put $Q_\sigma(x,y,a,b)=\sigma(x,y)Q_{xy}(a,b)$ and $P^\mu_\sigma(x,y,a,b)=\sigma(x,y)P^\mu_{xy}(a,b)$. Define the statistical strength in bits by
    $$
    S^{\mathrm{UC}}(Q)=\sup_{\alpha,\beta}\inf_\mu D_{\mathrm{KL},2}(Q_{\alpha\otimes\beta}\Vert P^\mu_{\alpha\otimes\beta}).
    $$
    
    Let $Q_{\mathrm{CHSH}}$ be the paper's two-setting, two-outcome CHSH behavior. With binary labels $0,1$ for settings and outcomes, the conditional probability is $(2+\sqrt2)/8$ when $a\oplus b=xy$ and $(2-\sqrt2)/8$ otherwise.
    
    Does there exist a two-singlet experiment as above involving a joint measurement on the pair of qubits held by at least one party, with
    $$
    S^{\mathrm{UC}}(Q)>2S^{\mathrm{UC}}(Q_{\mathrm{CHSH}})?
    $$

## Source or original work

    Wim van Dam, Richard D. Gill and Peter D. Grünwald, The Statistical Strength of Nonlocality Proofs, IEEE Transactions on Information Theory 51(8), 2812–2835 (2005), DOI 10.1109/TIT.2005.851738. Fixed text arXiv:quant-ph/0307125v2 (1 June 2004). §VI.D, Conjecture 5, p. 11. Strength is defined in §IV.B, Definition 2 (p. 8).

## Definitions and assumptions

    Each setting is a projective measurement with four nonzero, pairwise orthogonal projections summing to the identity. A joint measurement is witnessed by an outcome projector that cannot be written as $A\otimes B$ for single-qubit operators $A,B$. The setting marginals $\alpha,\beta$ and the local mixture $\mu$ have arbitrary nonnegative real weights summing to one. The divergence is $D_{\mathrm{KL},2}(q\Vert p)=\sum_{z:q(z)>0}q(z)\log_2(q(z)/p(z))$, with value $+\infty$ if $p(z)=0<q(z)$.
