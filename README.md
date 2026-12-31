# Individual contour integrals for a double exponential

[Caleb Briggs's question](https://mathoverflow.net/questions/443733/computing-residues-at-infty) asks how to compute contributions from infinity for the integrand $x^{2^{2^z}}/(2i\sin(\pi z))$. For real $0<x<1$, [the Lean theorem](formal/ResiduesAtInfinity.lean#L1935) gives **one local residue and an absolutely convergent series of integrals over the positive real axis for each of the contours below**.

For example, at $x=1/2$ the first integral is approximately $-0.010759697713-0.009241212167i$. Reversing the path changes the sign.

## Which contours?

Write $c=\log 2$, $t=-\log x$, and $a_k=(2\pi k+\theta)/c$ for $k\ge 0$ and $0<\theta<\pi/2$. Use the principal logarithm. In the $v=2^z$ plane take the path

$$
\gamma_k\colon\quad +\infty+i a_{k+1} \longrightarrow 1+i a_{k+1}
\longrightarrow 1+i a_k \longrightarrow +\infty+i a_k .
$$

Let $C_k=\operatorname{Log}(\gamma_k)/c$ and denote the oriented integral by $I_k$. Its value is [independent of the angle](formal/ResiduesAtInfinity.lean#L1489). More generally, [the same limit holds](formal/ResiduesAtInfinity.lean#L2225) for continuously differentiable paths in the upper $v$ half-plane with the same two decay regions at their ends. At each end the real part tends to $+\infty$ and the height eventually stays in a compact interval containing the reference height, with $y>0$ and $\cos(cy)>0$ throughout. The two truncations may tend to infinity independently.

## One ordinary residue

Put $p_k=(2k+1)\pi i/c$, $z_k=\operatorname{Log}(p_k)/c$ and define

$$
E(v)=\exp(-t e^{cv}), \qquad
K(v)=\frac{1}{2icv\sin(\pi\operatorname{Log}(v)/c)} .
$$

Keep a single path fixed and translate just the kernel. Set

$$
H(w)=\int_{\gamma_0} E(v)K(v+w)\,dv,\qquad
P(z)=-c^2 2^z H(2^z-p_0).
$$

Then

$$
I_k=\int_{C_k}\frac{x^{2^{2^z}}}{2i\sin(\pi z)}\,dz
=\operatorname*{Res}_{z=z_k}\frac{P(z)}{1+2^{2^z}}.
$$

The [kernel bound](formal/ResiduesAtInfinity.lean#L1699) $|K(v)|\le 1/(\pi\operatorname{Im}v)$ and the decay on the rays give holomorphy near every required translation. Since $p_k-p_0$ is a period of $E$, the translated integral is $I_k$. The denominator has derivative $-c^2p_k$ at $z_k$. The quotient may have a removable singularity when $I_k=0$.

## Computing the value

For $r>0$ let $A_k(r)=e^{-2\pi kr/c}\Gamma(1+ir/c)t^{-ir/c}$. The integral can be evaluated without integrating on a complex contour.

$$
I_k=-\sum_{m=0}^{\infty}
\frac{\exp((p_m-1)\pi i/2)}{c\,\Gamma(1-p_m)}
\int_0^\infty r^{-p_m}\frac{A_k(r)-A_{k+1}(r)}{ir}\,dr .
$$

Expanding the cosecant in odd frequencies gives the index $m$. The Euler integral with rate $-iv$ converts each power of $v$ into a Fourier integral. Shifting the vertical segment to the left after integration by parts gives the two Gamma terms. [Each integral converges absolutely](formal/ResiduesAtInfinity.lean#L1465), as does the series over $m$ at fixed $k$.

The distinction between the indices matters. For $d_k=2\pi k/c$ the [asymptotic formula](formal/ResiduesAtInfinity.lean#L2538) is

$$
I_k/K(i d_k)\longrightarrow -2\pi i/c .
$$

Hence [all sufficiently high indices give genuine simple poles](formal/ResiduesAtInfinity.lean#L2611) and [the sum of absolute values over $k$ diverges](formal/ResiduesAtInfinity.lean#L2575). The result concerns individual upper principal-sheet contours. It leaves open an integer-series rewrite with numerator $P$ and a prescription for combining all channels into the bilateral total.

## Verification

With Lean installed through [elan](https://github.com/leanprover/elan), run from the repository root

```sh
cd formal
lake exe cache get
lake --old env lean ResiduesAtInfinity.lean
```

The single proof file imports only Mathlib. Lean and Mathlib are pinned to 4.32.2. The axiom checks at the end print only `propext`, `Classical.choice` and `Quot.sound`.

The optional [numerical example](example.py) compares the Gamma series against direct contour quadrature. From the repository root run `uv run --script example.py --x 0.5 --k 0`. Its discrepancy is a numerical check without a certified error bound.
