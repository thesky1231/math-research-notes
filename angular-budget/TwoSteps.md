# Two-step information lost by directional widths

This companion to the [angular budget note](README.md) works in the scalar model. It gives a limitation of a particular state description. It does not show that the disk conjecture fails or that a one-sided upper estimate cannot work.

## A six-point calculation

Use six equally spaced angles. On every step take the pointwise maximum with the cyclic shift by one index, then remove its first harmonic. The two initial profiles below have zero first harmonic.

| Input | First maximum | After centering | Means through step two |
|---|---|---|---|
| $(12,0,6,6,6,0)$ | $(12,12,6,6,6,6)$ | $(9,9,6,9,9,6)$ | $5,8,9$ |
| $(11,2,2,11,2,2)$ | $(11,11,2,11,11,2)$ | $(11,11,2,11,11,2)$ | $5,8,11$ |

The first mean increment is three in both cases. The second increments are one and three. The [exact six-point check](six_points.py) uses rational arithmetic.

## A stronger continuous example

We will make the two initial profiles and every pair of first outputs agree in their directional widths. Nevertheless their mean increments on the next step differ. The angle pair used below is $(\pi/6,\pi)$.

For a real profile $f$ write $A(x)=(f(x)+f(x+\pi))/2$ and $B(x)=(f(x)-f(x+\pi))/2$. A first rotation uses $y=x-\theta$. The even part of the uncentered maximum is

$$
\frac{A(x)+A(y)+\max(|A(x)-A(y)|,|B(x)-B(y)|)}{2}.
$$

This follows from $|a+b|+|a-b|=2\max(|a|,|b|)$. Subtracting a first harmonic leaves this even part unchanged.

Put $\tau=\pi/6$. In the sector $x=j\tau+t$, $-\tau/2\le t<\tau/2$, choose a smooth even bump $b(t)$ supported strictly inside the interval, with $0\le b\le1$ and sector average at least $0.99$. Let $A$ be smooth and $\pi$-periodic, equal to $4(5-(j\bmod 6))$ on the support of the bump in each sector. Interpolate in the open gaps. Set

$$
s_j=(-1)^{\lfloor j/2\rfloor},\qquad c_j=(-1)^j s_j,\qquad
f_s(x)=A(x)+s_j b(t),\qquad f_c(x)=A(x)+c_j b(t).
$$

Both odd parts change sign upon a shift of $2\tau$. Their first harmonics vanish, since under that shift the first Fourier mode is multiplied by a number different from $-1$. The common even part also has zero first harmonic. Both profiles are therefore centered.

They have the same even part after **every** first rotation. If one of the two bumps is zero, the absolute difference of the odd parts is unchanged by the switch between $s$ and $c$. The same holds for two sectors of the same parity. In the remaining case the difference of the even parts has magnitude at least four, which dominates both odd differences. The displayed maximum formula proves the claim.

Now use the first rotation $\theta=\tau$. In each sector where $b(t)>0$ the winning sector is $j-1$ except at $j=0,6$, where it is $j$. Hence the odd part of the first maximum for $f_c$ is $c_{j-1} b(t)$ everywhere. For $f_s$ its sign array is

$$
d_j=s_{j-1}+2\mathbf1_{j=0}-2\mathbf1_{j=6}.
$$

It still consists of signs. Write $\gamma$ for the sector mean of $\cos t$ and $\beta$ for the sector mean of $b(t)\cos t$. Then $\gamma>0.9$ and $\beta\ge\gamma-0.01>0.89$. The first correction is zero for $f_c$. For $f_s$ the correction is $a\cos x$ where $a=2\beta/3$. Indeed the shifted $s$ sequence has zero first harmonic, the odd sine terms cancel by the even bump, and the two changes in the sign array contribute $2(2+2)\beta/12$.

The second rotation is by $\pi$. The mean increase equals the mean absolute odd part, since taking the maximum with the antipodal copy replaces the odd part by its absolute value. The two increases are therefore

$$
D_c=E b(t),\qquad D_s=E|d_j b(t)-a\cos x|.
$$

Here $E$ averages over all sectors and offsets. Because $0<a\le2/3$,

$$
|d_j b(t)-a\cos x|
\le b(t)-a d_j\cos x+2(1-b(t)).
$$

Also $E d_j\cos x=\gamma/3$. Consequently

$$
D_c-D_s \ge 2\beta\gamma/9-0.02 >0.15 .
$$

The strict gap persists on an open set of angle pairs by uniform continuity of these profiles and continuity of the correction. Adding the same sufficiently large constant to both smooth initial profiles makes them support functions of strictly convex bodies. The normalized width observations agree as asserted. The example does not assert a gap of a particular sign after averaging over every angle pair.

This is a written argument prepared for @thesky1231 with OpenAI Codex assistance.
