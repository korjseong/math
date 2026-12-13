# Stage 1: Whole-Space $\mathbb{R}^2$ Foundations, Global One-Sided Pressure Hessian, and Long-Time Gevrey-2 Stability of Compactly Supported Seeds

We consider the unforced 2D Incompressible Porous Media (IPM) equation on $\mathbb{R}^2$:
$$\partial_t \rho + u\cdot\nabla\rho = 0, \qquad u = -\mathbb{P}(\rho e_2) = -\rho e_2 - \nabla p, \qquad \Delta p = -\partial_{x_2}\rho,$$
where $\mathbb{P} = I - \nabla\Delta^{-1}\operatorname{div}$ is the Leray projector on $\mathbb{R}^2$, so in Fourier variables $\widehat{\nabla^2 p}_{jk}(\xi) = -i \frac{\xi_j\xi_k\xi_2}{|\xi|^2}\hat{\rho}(\xi)$.
Note that odd symmetry $\rho(t,-x) = -\rho(t,x)$ is preserved, implies $u(t,-x) = -u(t,x)$, and pins the origin $u(t,0) \equiv 0$.

---

## Lemma 1.1 (Non-Existence of Compactly Supported Stationary States)
Let $\rho \in C_c^1(\mathbb{R}^2)$ be a stationary solution of 2D IPM ($u\cdot\nabla\rho = 0$, $u = -\mathbb{P}(\rho e_2)$). Then $\rho \equiv 0$.

**Proof.** Since $\rho \in C_c^1(\mathbb{R}^2)$, $u \in L^2(\mathbb{R}^2)$ and $\operatorname{div} u = 0$. Testing $u\cdot\nabla\rho = 0$ against $x_2$ (justified by compact support of $\rho$):
$$0 = \int_{\mathbb{R}^2} x_2 (u\cdot\nabla\rho)\,dx = -\int_{\mathbb{R}^2} u_2 \rho\,dx = -\langle u, \rho e_2 \rangle_{L^2} = \langle u, -\mathbb{P}(\rho e_2)\rangle_{L^2} = \|u\|_{L^2(\mathbb{R}^2)}^2.$$
Thus $u \equiv 0$. Taking the curl gives $0 = \nabla^\perp\cdot u = -\partial_{x_1}\rho$, and compact support of $\rho$ forces $\rho \equiv 0$. $\square$

---

## Gevrey-2 Banach Algebras on $\mathbb{R}^2$
For $A > 0$, define the $L^\infty$- and $W^{1,4}$-based Gevrey-2 norms:
$$\|g\|_{G^\infty_A} := \sum_{m=0}^\infty \frac{A^{-m}}{(m!)^2} \max_{|\alpha|=m} \|\partial^\alpha g\|_{L^\infty(\mathbb{R}^2)}, \qquad \|g\|_{G^{1,4}_A} := \sum_{m=0}^\infty \frac{A^{-m}}{(m!)^2} \max_{|\alpha|=m} \|\partial^\alpha g\|_{W^{1,4}(\mathbb{R}^2)},$$
where $\|h\|_{W^{1,4}} := \|h\|_{L^4} + \|\nabla h\|_{L^4}$.
Since $\sum_{|\beta|=k, \beta\le\alpha}\binom{\alpha}{\beta} = \binom{m}{k}$ and $\binom{m}{k}\frac{(k!)^2((m-k)!)^2}{(m!)^2} = \binom{m}{k}^{-1} \le 1$, we have exact algebra estimates:
$$\|fg\|_{G^\infty_A} \le \|f\|_{G^\infty_A}\|g\|_{G^\infty_A}, \qquad \|fg\|_{G^{1,4}_A} \le C_0 \|f\|_{G^\infty_A}\|g\|_{G^{1,4}_A}, \qquad \|fg\|_{G^{1,4}_A} \le C_1 \|f\|_{G^{1,4}_A}\|g\|_{G^{1,4}_A},$$
with $C_0, C_1$ universal constants independent of $A$. Moreover, since $\mathbb{P}$ and $\mathcal{R}_j\mathcal{R}_k$ commute with $\partial^\alpha$ and are bounded on $L^4(\mathbb{R}^2)$ with universal norm $C_4$,
$$\|\mathbb{P}(g e_2)\|_{G^{1,4}_A} \le C_4 \|g\|_{G^{1,4}_A}, \qquad \|\nabla^2 p\|_{L^\infty} \le C_{\mathrm{Sob}}\|\nabla^2 p\|_{W^{1,4}} \le C_{\mathrm{Sob}} C_4 \|\partial_2 g\|_{W^{1,4}}.$$

---

## Lemma 1.2 (Explicit Odd Gevrey-2 Asymmetric Profile & Global $\mathbb{R}^2$ One-Sided Pressure Hessian)
Let $\varphi(t) := \exp(-(1-t^2)^{-1})\mathbf{1}_{|t|<1}$ ($c_\varphi = e^{-1}$, $\mu_\varphi = \int_{-1}^1 \varphi(t)\,dt \in (0, 2e^{-1})$).
For any $w \in (0, 1/4)$, define the $2\pi$-periodic even mean-zero Gevrey-2 function
$$h_w(s) := \frac{1}{c_\varphi}\varphi\left(\frac{s}{w}\right) - \frac{w\mu_\varphi}{2\pi c_\varphi} \quad (s \in [-\pi, \pi]), \qquad f_w(s) := \int_0^s h_w(\tau)\,d\tau.$$
Then $f_w$ is odd, $2\pi$-periodic, mean-zero, Gevrey-2, satisfies $h_w(0) \in (3/4, 1)$, $h_w(s) \ge -w$ everywhere, and $\|f_w\|_{L^\infty(\mathbb{R})} \le \pi w$.

Now let $k = (-\sin\delta, \cos\delta)$ with $\delta \in (0, \pi/6)$, $\Gamma > 0$, $\eta \in (0, \frac{1}{4}\Gamma\cos\delta)$, $w := \frac{\eta}{\Gamma\cos\delta} \in (0,1/4)$, $\lambda > 0$, $R > 0$, and let $\chi \in G^2_c(B_R(0))$ be radial with $0 \le \chi \le 1$, $\chi \equiv 1$ on $B_{R/2}(0)$, and $\|\nabla^j \chi\|_{L^\infty} \le C_j R^{-j}$. Set
$$f(s) := \frac{\Gamma}{\lambda h_w(0)} f_w(s), \qquad g(x) := f(\lambda k\cdot x), \qquad \rho(x) := \chi(x) g(x).$$
Then $\rho \in G^2_c(B_R(0))$ is odd, $\nabla\rho(0) = \Gamma k$, $\|g\|_{L^\infty} \le \frac{4\pi\eta}{\lambda}$, $\|\nabla g\|_{L^\infty} \le 2\Gamma$, and the pressure Hessian $\nabla^2 p = (\mathcal{R}\otimes\mathcal{R})\partial_2 \rho$ and velocity gradient $\nabla u = -e_2\otimes\nabla\rho - \nabla^2 p$ satisfy globally on $\mathbb{R}^2$:
1. $\nabla^2 p(x) = -\chi(x)\,\lambda\cos\delta\, f'(\lambda k\cdot x)\,(k\otimes k) + E(x)$, where
   $$E_{jk}(x) = -\frac{1}{4}\big(\delta_{jk}\partial_2\chi + \delta_{j2}\partial_k\chi + \delta_{k2}\partial_j\chi\big)(x) g(x) + \mathrm{p.v.}\int_{\mathbb{R}^2} K_{jk2}(x-y)\big(\chi(y) - \chi(x)\big) g(y)\,dy$$
   satisfies the uniform global bound
   $$\|E\|_{L^\infty(\mathbb{R}^2)} \le C_{\mathrm{CZ}} \frac{\eta}{\lambda R}\left(1 + \log\left(e + \frac{\lambda R \Gamma}{\eta}\right)\right).$$
2. Consequently, whenever $\lambda R \ge C_1 \log(e + \frac{\Gamma}{\eta})$ (with $C_1$ universal),
   $$\nabla^2 p(x) \preceq 2\eta I \quad \text{and} \quad \|\nabla u\|_{L^\infty(\mathbb{R}^2)} \le 2\Gamma\sin\delta + 2\eta \qquad \forall x \in \mathbb{R}^2.$$

---

## Lemma 1.3 (Long-Time $W^{1,4}$-Gevrey-2 Stability & Hessian Persistence of the Compact Seed $\rho^{(0)}$)
Fix $\delta_0 \in (0, 1/10)$, $\Gamma_0 = 1$, $\eta_0 = 1/4$, horizon $T_0 := \frac{4}{\delta_0^2}$, and radial cutoff $\phi \in G^2_c(B_1(0))$ with $0 \le \phi \le 1$, $\phi \equiv 1$ on $B_{1/2}(0)$. Let $f_0(s) := \frac{1}{h_{w_0}(0)} f_{w_0}(s)$ with $w_0 = \frac{\eta_0}{\cos\delta_0}$ and $k_0 = (-\sin\delta_0, \cos\delta_0)$. For $R_0 \ge 1$, define the odd compactly supported initial datum
$$\rho^{(0)}_0(x) := \frac{1}{R_0}\phi(x) f_0(R_0 k_0\cdot x) \in G^2_c(B_1(0)).$$
Then for every $\varepsilon_0 \in (0, 1/10)$ and integer $k \ge 4$, there exists $R_0 = R_0(\delta_0, \varepsilon_0, k) \ge 1$ such that the exact unforced 2D IPM solution $\rho^{(0)}(t, x)$ exists smoothly in $G^2_c(\mathbb{R}^2)$ on $[0, T_0]$ and satisfies:
1. $\operatorname{supp}(\rho^{(0)}(t)) \subset B_{1 + 1/4}(0)$ for all $t \in [0, T_0]$.
2. Setting $\tilde{\rho}(t, X) := R_0 \rho^{(0)}(t, X/R_0)$ and $\tilde{\rho}_{\mathrm{approx}}(X) := \phi(X/R_0) f_0(k_0\cdot X)$, the error $w := \tilde{\rho} - \tilde{\rho}_{\mathrm{approx}}$ satisfies
   $$\sup_{t \in [0, T_0]} \|w(t)\|_{W^{k,4}(\mathbb{R}^2)} \le \varepsilon_0, \qquad \sup_{t \in [0, T_0]} \|w(t)\|_{G^{1,4}_{A(T_0)}} \le \varepsilon_0$$
   for an explicit Gevrey-2 parameter $A(T_0) = A_0 \exp(C T_0)$ **independent of $R_0$**.
3. Global one-sided pressure Hessian persistence: $\nabla^2 p^{(0)}(t, x) \preceq 3\eta_0 I$ for all $(t, x) \in [0, T_0]\times\mathbb{R}^2$.
4. On $B_{1/4}(0)$, $\nabla\rho^{(0)}(t, x) = f_0'(R_0 k_0\cdot x) k_0 + O(\varepsilon_0)$ uniformly for $t \in [0, T_0]$ (in particular $\nabla\rho^{(0)}(t, 0) = k_0 + O(\varepsilon_0)$).
