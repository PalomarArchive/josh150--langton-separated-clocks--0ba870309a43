# Optimal separated clocks for cyclic Langton ants

**Research draft · 16 December 2026**  
AI-assisted work awaiting independent human review. [Provenance and verification scope](../README.md).

## Abstract

How much can a clock certify if it scores the ant and the board separately? On an $n$ by $n$ square require a gain of at least one on every internal move. We allow any function of the whole coloring as the board score. For a fixed cyclic word with positive fractions $p,q$ of right and left turns, the infimum of the range has order $\lambda^n/\sqrt n$, where $\lambda^2=1+2/(pq)$. For the two-phase ant we determine the minimum head and board ranges simultaneously. The optimal clock on an odd square can be identified with a construction of imfinn. On an even square the average of its four central translates is optimal. The normalized total range has distinct parity limits in ratio $4/3$. We also characterize when a fixed head score forces every minimizing board score to be additive.

## 1. Scope and antecedents

A cyclic ant reads a phase at the occupied cell, turns a quarter turn according to that phase, increments that phase modulo the word length, and moves one unit in its new heading. Fix one of the two invariant choices of arrival axis. Vertical arrivals occur on one parity of $x+y$, horizontal arrivals on the other. Both signs of the allowed heading are permitted, including arrivals whose predecessor lies outside the square.

A pose $P$ consists of position and incoming heading. A coloring $C$ assigns a phase independently to every site of $\{0,\ldots,n-1\}^2$. A **separated clock** has value $J(P)+F(C)$ and satisfies

$$
J(P')+F(C')\ge J(P)+F(C)+1
$$

for every coloring and every allowed pose for which the destination is inside. Write $H=\operatorname{osc}J$, $B=\operatorname{osc}F$, where oscillation means maximum minus minimum. Independence of the two inputs gives total range $H+B$. Let $M_n$ be its infimum for the word and class in question. This bounds the number of internal moves from above. Counting the first step landing outside adds one. Lower bounds on $M_n$ concern the power of this certificate class. They imply no comparable lower bound on any trajectory.

[Ke's exponential clock](https://www.kehao.me/papers/langtons-ant-clock/paper-v0.4.1.pdf) motivates the optimization. In [Ke's separated phase clocks, Lemma 2.1](https://doi.org/10.5281/zenodo.23844710), a constant increment on the plane forces additivity. Variable gains on a finite domain allow slack and missing transitions. We use the same context independence of a one-site change, now for inequalities.

For the classical ant, imfinn's [barrier](https://github.com/imfinn/langton-two-black/blob/09b7576aaf16819cc0595cb70ded8d3bd8789a4c/positive_speed/Langton/SquareClockBarrier.lean#L279-L324) bounds the head range and hence the total range for arbitrary board scores in either fixed arrival class. The total range is at least $3^{n-5}/\sqrt n$ for $n\ge4$. The [centered construction](https://github.com/imfinn/langton-two-black/blob/09b7576aaf16819cc0595cb70ded8d3bd8789a4c/positive_speed/Langton/SquareTimeClock.lean) gives matching order. Upstream true denotes left, so we encode phase $i$ by the negation of its turn bit and complement our even-vertical flag to obtain the upstream horizontal flag. [Source notes](SOURCES.md#imfinn) give the state correspondence. The questions here concern general mixed words and exact simultaneous binary thresholds. The repository also [reports a stronger confinement bound](https://github.com/imfinn/langton-two-black/blob/55d4e6d3c6/positive_speed/GROWTH.md) with base $(3+\sqrt{17})/4$ using extra information. This makes it particularly useful to know what separation costs.

We also ask when every optimal field must be additive. No priority claim is intended. [Source comparison](SOURCES.md).

## 2. Fixed heads and product constraints

Fix $J$. Each allowed move reading phase $i$ at $z$ imposes an arc $i\to i+1$ of weight $1+J(P)-J(P')$ at that site. Keep the largest weight for duplicate arcs. The required field change is at least this weight in **every** context of the other cells.

**Walk convention.** Each ant site has finitely many weighted arcs. More generally, suppose a feasible relation on a finite alphabet allows infinitely many weights for one ordered pair. Replace each nonempty family by its supremum. A feasible potential difference bounds the family above, so its supremum is a finite real. Satisfying all the original inequalities is equivalent to satisfying the supremum inequality. Leave missing pairs absent. Walks below use this finite reduced graph. A maximizing walk in it need not use weights attained in the original relation. Lean defines the lower envelope directly by taking the pointwise infimum of nonnegative feasible potentials.

**Proposition 1.** An arbitrary feasible field can be replaced by a sum of site functions with the same head table and no increase in field or total range. This holds simultaneously for all upper budgets.

Indeed, in the language of difference constraints, each site graph has no positive cycle by feasibility. Let $h_z(i)$ be the maximum weight of a walk ending at $i$, including empty walks. Removing cycles suffices to attain the maximum. Extending a walk by an arc shows that $h_z$ is feasible. Given $C$, concatenate maximizing walks at the different sites starting at their respective initial phases. Each comparison uses its own allowed pose. Telescoping the field differences gives

$$
0\le\sum_z h_z(C_z)\le F(C)-\min F.
$$

These comparisons need not form an ant orbit. Thus the least field range is $\sum_z D_z$, with $D_z=\max_i h_z(i)$, since each $h_z$ has minimum zero. A positive cycle makes the problem infeasible. For a constant word and $n\ge3$ there is an internal four-cycle of the required handedness, which can be repeated until the phases return. The equality of infima then holds vacuously.

The direct Lean reduction instead takes the smallest excess of a given field over its minimum on a coordinate slice, minimizing that excess over contexts. Each inequality survives by taking a minimizing context at its destination. Changing each coordinate once to a minimizing phase bounds the sum of excesses by the available total drop. The graph proof uses the standard potential method for [difference constraints](https://ocw.mit.edu/courses/6-046j-design-and-analysis-of-algorithms-spring-2015/312f4a419009b58f8147b75975db4347_MIT6_046JS15_lec11.pdf#page=7).

**Register extension.** Take a finite set of registers with independent finite nonempty alphabets, which may differ. Fix a real score $J$ on any control set, even an infinite one. Each rule tests and rewrites a single register and applies for every assignment of the other registers. If $J+F$ gains at least one on every such rule, there are local tables whose sum can replace $F$ with the same $J$ and no increase in the range of $F$.

For a rule from $q$ to $r$ changing $i$ to $j$ at $z$, use the weight $1+J(q)-J(r)$. Each slice of $F$ at $z$ is a feasible potential. Subtract its minimum. The least nonnegative potential $h_z$ lies below every such normalized slice. Starting at any memory $p$, minimize each coordinate once, keeping the others fixed at their current values. When coordinate $z$ is reached it still has its original value $p_z$, so the drop at this step is at least $h_z(p_z)$. Summing gives $0\le\sum_z h_z(p_z)\le F(p)-\min F$. Only one summand changes on a rule, so the replacement satisfies every gain inequality. The argument needs the full product of memories. In [Registers.lean](../Lean/Separated/Registers.lean) the ant's pose serves as control and the old cell as the register.

## 3. Sharp order for every mixed word

**Theorem 2.** For a fixed mixed word of length $m$ and either class,

$$
M_n=\Theta_W(\lambda^n/\sqrt n),\qquad \lambda=\sqrt{1+2/(pq)}.
$$

By Proposition 1 use an additive field with tables $\phi_z$. Start with side $2k+2$ and divide the board into four quadrants by the central seams. Each unit face is a directed circuit, with handedness alternating across adjacent faces. At a site the rays toward the seams form one incoming and one outgoing inner edge $I,O$. The other two are $I',O'$. An arrival from outside is allowed. A departure outside carries no constraint. An edge crossing a seam is inner at both ends.

Call the turn pairing $I$ with $O$ a reversal, and likewise for the two outer rays. The other pairings go through. Write $r$ for the reversal frequency at this site, $c=1-r$. Let $d,e$ be the mean site increments on reversal and through phases. Cyclicity gives $rd+ce=0$.

### Two lower bounds

Fold face indices by reflection from the outside, so a face with lower left corner $(u,v)$ receives indices $(\min(u,2k-u),\min(v,2k-v))$. Its letter frequency $r_{ij}$ alternates between $p,q$. For nonnegative sources $s$ use zero on negative indices and put

$$
T_{ij}=T_{i-1,j}+T_{i,j-1}+\frac{1+r_{ij}}{1-r_{ij}}T_{i-1,j-1}+s_{ij},
\qquad L(s)=4\sum_{\text{actual faces}}r_{ij}T_{ij}.
$$

Weight each face circuit by $r_{ij}T_{ij}$, distributing a turn's weight equally over phases of its letter. The head terms cancel. At a site indexed by its distances $i,j$ from the outside sides, write $A=T_{ij}$, $U=T_{i-1,j}$, $V=T_{i,j-1}$ and $C=T_{i-1,j-1}$. The two reversal weights are $rA,rC$ and the through weights are $cU,cV$. Subtract $rC$ from both reversals and add it to each through turn. All weights remain nonnegative. This preserves the incoming and outgoing totals and creates no missing turn since $C=0$ on the boundary. The net site contribution is

$$
r(A-C)d+[c(U+V)+2rC]e=rs_{ij}d.
$$

For $s^B_{ij}=1/r_{ij}$ we get $B\ge L(s^B)$ because $d$ cannot exceed the site's range. For the unit source $s^H$ at $(0,0)$ only the four corner contributions remain. At each corner replace the weight $r$ on $I\to O$ by $r^2$ on that turn and $rc$ on $I'\to O$. This cancels the field and introduces $pq[J(I)-J(I')]$. Hence $4pqH\ge L(s^H)$.

### A matching construction

Sweep outward starting at zero on the seams. If the horizontal and vertical inner magnitudes are $x,y$, put

$$
z=x+y,\quad t=(1+rz)/c,\quad
X=y+t,\quad Y=x+t
$$

for the outer horizontal and vertical magnitudes. Give travel outward positive sign and inward negative sign. Use the same convention for virtual arrivals. Assign increments $1+z$ on reversals and $1-t$ on through turns. Their weighted mean vanishes, so cumulative sums give a cyclic table. The head gains are $-z$ on inner reversal, $t$ on either through turn, and $z+2t$ on outer reversal. Every positively weighted constraint above is tight. In particular $\sum(1+z)=L(s^B)$. With $a=\min(p,q)$ each site's range is at most $m(1+z)/a$. Following the predecessor of each outer magnitude back to a seam bounds it by $\sum t\le L(s^B)/a$. The resulting total is at most $(m+2)L(s^B)/a$.

### Estimating the two certificates

A unit source counts paths with horizontal and vertical weight one and diagonal weight $(1+r)/c$ at the landing face. Extend the alternating pattern to the quadrant. Call the diagonal weights at the source color and the other color $\alpha,\beta$. Then $\alpha\beta=\lambda^2$ and $4+\alpha+\beta=1+\lambda^2$. Mark each single-axis step by $u$. The total weight $T_d(u)$ at coordinate sum $d$ from the source satisfies

$$
T_0=1,\quad T_1=2u,\quad
T_d=2uT_{d-1}+\gamma_dT_{d-2},
$$

where $\gamma_d$ is $\alpha$ for even $d$ and $\beta$ otherwise. The two-step matrix on successive even and preceding odd terms has determinant $\lambda^2$ and trace $4u^2+\alpha+\beta$. At $u=1$ its eigenvalues are $1,\lambda^2$. In particular

$$
T_{2j}(1)=1+(3+\alpha)\frac{\lambda^{2j}-1}{\lambda^2-1}.
$$

For any pattern of diagonal and single-axis steps, all assignments of directions to the $h$ single steps have equal weight. At distance $2k$, the fraction reaching $(k,k)$ is at least $4^{-k}\binom{2k}{k}$ by monotonicity of the central binomial probability. Stirling's formula gives $L(s^H)=\Omega_W(\lambda^{2k}/\sqrt{k+1})$ already at the center face.

At $u=1/2$ the largest eigenvalue is strictly smaller than $\lambda^2$ by the trace and determinant. Hence $T_d(1/2)=O_W(\mu^d)$ for some $\mu<\lambda$, including odd terms by the recurrence. Choose $\epsilon>0$ with $2^\epsilon\mu<\lambda$. Paths with $h<\epsilon d$ contribute at most $2^{\epsilon d}T_d(1/2)$. Among the rest any one endpoint receives at most an $O(1/\sqrt{d+1})$ fraction by the maximum binomial probability. Thus a specified endpoint receives $O_W(\lambda^d/\sqrt{d+1})$.

At displacement sum $2k-j$ there are at most $4\binom{j+3}3$ source and target pairs. The four nonnegative distances to the two outer and two inner sides sum to $j$, and each target has multiplicity at most four. Sum first for $j\le k$, then bound the remaining geometrically decreasing tail with its cubic factor. Since the field sources are bounded, $L(s^B)=O_W(\lambda^{2k}/\sqrt{k+1})$. Restricting a larger clock to a smaller square by fixing deleted phases preserves legality and cannot increase range. Adjacent even sizes therefore give the odd-size estimates as well. This proves Theorem 2.

## 4. Exact prices for RL and LR

**Theorem 3.** Let $S_k=\sum_{j=0}^k4^j\binom kj^2$. The least head and field ranges, attained together in either class, are

$$
\begin{array}{c|cc}
n&H_{\min}&B_{\min}\\ \hline
2k+1&2(S_k-1)&S_{k+1}-1-4(k+1)^2\\
2k+2&S_{k+1}-S_k-2&(S_{k+2}-S_{k+1})/2-1-(2k+3)^2 .
\end{array}
$$

The first six totals are $0,6,24,106,272,998$. Here $k\ge0$. For a singleton there are no internal constraints.

**Even sizes.** In §3 we have $t=2+x+y$. The site range is exactly $1+x+y$, so the field bound is tight. Write $X(i,j)$ for the inner horizontal amplitude in a quadrant indexed outward from zero. The vertical amplitude is $X(j,i)$. Then

$$
X(0,j)=0,\qquad X(i+1,j)=2+X(i,j)+2X(j,i).
$$

Both coordinates are nondecreasing by induction on their sum. The extreme head values $X(k,k)$ and $-X(k+1,k)$ occur together at each corner, including the virtual arrival. Consequently the corner bound is tight.

**Odd sizes.** For side $2k+1$, $k\ge1$, center coordinates at the middle site. Fold the faces as before, now using $\min(u,2k-1-u)$ and its vertical counterpart. Each folded face occurs four times. Use the same two sources, with $r=c=1/2$, off the central row and column. On the axes leave the incident face turns unchanged. Reflection pairs opposite letters with equal weights, so the field cancels. The off-axis switches and corner substitutions of §3 give the same two lower bounds.

For a radial edge on an axis between distances $d-1,d$ use signed amplitude $u_d=(-1)^{d-1}/2$. At axial distance $d\ge1$ give transverse edges amplitude $1+u_d$. Use zero field on the axes. As before multiply amplitudes by $+1$ for travel outward and $-1$ inward. At the center the gain is $1/2-(-1/2)=1$. Elsewhere on the axes the gain is either $(1+u_d)-u_d$ or $-u_d-(-1-u_d)$.

Off the axes let $a,b\ge1$ denote absolute distances and take inner amplitudes $Z(a,b),Z(b,a)$ with $Z(1,b)=1+u_b$ and the same recurrence as $X$. Use the increments of §3. The field bound is again tight. Every inner amplitude is at least $1/2$, so a first-coordinate step adds at least three. A second-coordinate step loses at most one on the initial row. By the recurrence each subsequent row gains at least $-1+2\cdot3=5$ in that direction. Thus $P=Z(k,k)$ dominates every inner amplitude. All head scores lie between $-(2+3P)$ and $P$, both realized at each corner. This proves equality in the head bound.

**Evaluation.** Set $K(i,j)=\sum_t4^t\binom it\binom jt$, the [weighted Delannoy array A081578](https://oeis.org/A081578), with [diagonal A084771](https://oeis.org/A084771). Pascal's identity gives $\Delta_i\Delta_j K=4K$ for forward differences, with boundary values one. For either sweep let $L=1+x+y$ be the local range off the axes. Extend the odd sweep by $Z(0,b)=-Z(1,b)$ for $b>0$, $Z(a,0)=u_a$ for $a>0$, $Z(0,0)=-1/2$. The recurrence then holds on the axes too, with $L=0$ there.

The recurrence says adjacent horizontal amplitudes sum to $2L$ at the inner endpoint, and similarly vertically. Summing $L=1+x+y$ over the corners of a unit cell and pairing amplitudes gives $\Delta_i\Delta_j(L+1)=4(L+1)$. Its boundary values are one for odd squares and $2+2i$ on either boundary for even squares. Thus by induction

$$
L_{\rm odd}(i,j)=K(i,j)-1,\qquad
L_{\rm even}(i,j)=\frac{K(i+1,j+1)-K(i,j)}2-1.
$$

The head range is twice the corner value of $L$. The field range is four times the sum over $0\le i,j\le k$. Telescoping the mixed difference gives $4\sum_{i,j=0}^k K(i,j)=S_{k+1}-1$. For the shifted sum it gives $S_{k+2}-2(1+4(k+2))+5$. Substitution proves the table.

**Parity limits.** Taking the constant term of $(1+2e^{it})^k(1+2e^{-it})^k$ gives

$$
9^{-k} S_k=\frac1{2\pi}\int_{-\pi}^\pi ((5+4\cos t)/9)^k\,dt.
$$

With $u=t\sqrt k$ the integrand tends to $\exp(-2u^2/9)$ and is dominated on its expanding support by $\exp(-8u^2/(9\pi^2))$ using $1-\cos t\ge 2t^2/\pi^2$. Hence $S_k\sim 3\cdot9^k/\sqrt{8\pi k}$. The totals are asymptotic to $11S_k$ and $44S_k$ respectively. Therefore $M_n\sqrt n/3^n$ tends to $11/(2\sqrt\pi)$ along odd sides and $22/(3\sqrt\pi)$ along even sides.

## 5. Which clock attains these prices?

The earlier construction by imfinn is optimal on a centered odd square. On an even square average the four translates centered at its four middle sites, each restricted to the board. This gives the even optimum. A single translate need not do so. On side two the centered-at-a-corner clock has head range eight, whereas averaging gives two.

Here is the identification. Write $e(a,b)=(a+b)\bmod 2$, with absolute displacement along the direction of travel first. In the notation of [SquareTimeClock.lean](https://github.com/imfinn/langton-two-black/blob/09b7576aaf16819cc0595cb70ded8d3bd8789a4c/positive_speed/Langton/SquareTimeClock.lean), $G(a,0)=0$, $G(1,b)=e(0,b)$, and for $a,b\ge1$,

$$
G(a+1,b)=G(a,b)+2G(b,a)+2e(a,b).
$$

The outward score at $a>0$, less $1/2$, is $2G(a,b)+e(a,b)-1/2$. Flipping parity in the recurrence shows it is exactly $Z(a,b)$, including $b=0$. The inward score less $1/2$ is $-Z(a+1,b)$, also valid when $a=0$, where it equals $Z(0,b)$. Off the axes the absolute field difference is $2(G(a,b)+G(b,a)+e(a,b))=L_{\rm odd}(a,b)$, and on the axes it vanishes. Thus the original clock attains the odd prices including the singleton case.

For even sides index a site from the central seams by $i,j\ge0$. Its absolute displacements from the four centers in a fixed order of axes are the four pairs in $\{i,i+1\}\times\{j,j+1\}$. Let $A$ average a table over these pairs. Since $Z(0,b)+Z(1,b)=0$, we have $(AZ)(0,j)=0$. Averaging preserves the affine recurrence and commutes with transposition. Thus $AZ=X$. Inward scores obey the same shifted formula. For the field, the sign at each site is fixed across all nonzero contributions. Indeed the phase factor times the site's parity factor in imfinn's charge is the sign of the allowed arrival axis there. The remaining sign is the product of signs of the two displacements. Translating between adjacent middle sites cannot reverse either sign without hitting zero. Hence the absolute difference of the averaged field is the average of the gaps, namely $1+X(i,j)+X(j,i)$. Freezing exterior cells affects only an additive constant in a fixed class. Averaging preserves every gain inequality. This proves the identification.

## 6. When must every optimal field be additive?

Fix a feasible head table. The compared rigidity criterion uses finitely many coordinates with a common finite nonempty alphabet and feasible one-coordinate difference constraints. Use the reduced graph of §2 throughout, including for critical phases and heaviest walks. Retain $h_z,D_z$ from §2. Let $l_z(i)$ be the maximum weight starting at $i$, and set $g_z=D_z-l_z$. A phase is **critical** if $h_z(i)=g_z(i)$, equivalently it belongs to a heaviest walk. A site is **forced** if all feasible site functions have the same differences, with no range cap imposed.

**Theorem 4.** Every minimum-range field for this head is additive up to a constant if and only if at least one of the following holds.

1. Every phase at every site is critical.
2. At most one site is unforced.

For a cyclic word of length at least two, a site is forced exactly when all its arcs exist and their maximal weights sum to zero.

**Proof.** Each $g_z$ is feasible by extending a walk at its start, and $0\le h_z\le g_z\le D_z$. Concatenating walks in both directions bounds every optimal field normalized to minimum zero between $\sum h_z$ and $\sum g_z$. Condition 1 forces equality. Under condition 2 subtract $\sum h_z$. The remainder is constant in every forced coordinate, so it depends on at most one coordinate.

Otherwise choose a site $z$ with some $s=g_z-h_z>0$ and a different unforced site $u$. The function $s$ also vanishes somewhere, since $h_z$ attains $D_z$. Choose a feasible function on $u$ whose difference from $h_u$ is nonconstant, and translate it until this difference $t$ has minimum zero. Define

$$
F(C)=\sum_v h_v(C_v)+\min\{s(C_z),t(C_u)\}.
$$

This is the pointwise minimum of two feasible additive functions, hence feasible by applying each difference constraint at the minimizing destination. It lies between $\sum h_v$ and $\sum g_v$, so is optimal. Choose a zero and a positive argument of each of $s,t$. On the resulting rectangle the mixed second difference is nonzero. Every additive function has zero mixed second differences. This proves necessity.

For cyclic site graphs take the maximum weight on each present successor arc. For a full cyclic graph with zero sum every inequality must be tight. Conversely, if an arc is missing or the sum is negative, a feasible function has a phase with no outgoing arc or with positive outgoing slack. Increasing that entry slightly preserves feasibility and changes a difference. Equivalently, all arcs being tight for $h_z$ is exactly the forced case. ∎

For two phases each phase lies on a heaviest walk, using empty walks if the maximum is zero. Therefore **every field-optimal or total-optimal separated clock for RL or LR has an additive field**. A total minimizer must minimize the field range for its own head. The fixed-head theorem by itself does not classify the possible optimal head tables for longer words.

### A three-phase field exception

On side two in the class with a left-turning circuit, rotate RRL to LRR. Give internal arrivals score zero and opposite arrivals score $-3$. Sum the site table $(0,1,0)$ and add one if two fixed distinct sites both have phase 2. The L move increases the field by one and neither R move loses more than two. The interaction has a nonzero mixed difference. The field range is four, which is minimal since the four L increments can be applied one per site and the head differences telescope. Thus three phases already suffice for a nonlinear field optimum.

### A five-phase exception

On side two take the class whose internal circuit turns left. Rotate RRLRL to LRLRR. Internal arrivals score zero and opposite arrivals score $-2$. With zero-based phases put $h=(0,1,0,1,0)$ and add to $\sum_z h(C_z)$ the indicator that two fixed distinct sites are both in phase 4. The two L transitions need gain one from the field and each R transition needs at least $-1$. Only the final R can lose the extra unit. The field range is four and the mixed difference on phases 3 and 4 is one.

For optimality let $I_z,U_z$ denote internal and opposite arrival scores. The unique internal destination is the next circuit arrival. Summing the five inequalities around a phase cycle and then over all four sites gives $H\ge5/3$. Using a single L increment at each site gives $B\ge4$. Using the first three increments LRL at each site gives $B\ge4(3-H)$, since the four internal head differences telescope and there is one opposite arrival per site. These field comparisons concatenate as in §2. If $H\ge2$ the first field bound gives total at least six, and otherwise the second gives strictly more. Thus the example is a nonlinear total minimizer.

The fixed-head criterion and five-phase example originated in a Claude review of this project. The minimum-of-two-functions proof above generalizes that review's cyclic argument. The exact prices, comparison and rigidity results concern clocks evaluated on all states. Reachable subsets, clocks with memory and blank-grid asymptotics are separate problems.
