# OQP 35 — Universal necessary conditions

## Domains and reductions

The trusted data are the declarations of `OpenQuantumProblem35` in the sealed challenge. In particular, normalization uses the Euclidean norm of a state vector. The point probabilities use the complex norm. The purity expression uses a matrix trace. The rank is the complex rank of the displayed rectangular coefficient matrix.

`Marginals` builds an equivalence between prefix–suffix pairs and permuted configurations. Extending an arbitrary set of sites to half the parties gives the required permutation. The diagonal entry of the specified reduction gives a cylinder of mass $d^{-m}$ for $m=⌊n/2⌋$. Summing over one free letter at a time proves the same formula for every smaller cylinder. `LocalObservables` also uses the off-diagonal entries. The factors outside the selected prefix are identities and force the two suffixes to coincide. The sum over that suffix is exactly the reduced density matrix. For local operators supported on at most $m$ sites the expectation therefore equals the product of their traces divided by $d^n$.

## Ternary support

Fix a center and write $a_k$ for its shell masses. Double counting pairs of a word and a set of $j$ matching sites gives

$$\sum_k {11-k \choose j} a_k={11\choose j}/3^j,\qquad 0\le j\le5.$$

For $f(k)=(5-k)(6-k)(8-k)(9-k)(11-k)$ the coefficients of $\binom{11-k}{j}$ in increasing order are $0,40,-80,120,-144,120$. At $k=10$, the value is 40, which already rules out the illustrative coefficient list in SKILL.md. The Lean proof combines the five moment equations with those integer coefficients and verifies the resulting identity

$$23760a_0+11200a_1+4536a_2+1440a_3+280a_4+16a_7+40a_{10}=880/27.$$

Thus $a_0\le1/729$. Equality forces the six other displayed masses to vanish. Solving moments zero through four gives the remaining masses in order of increasing distance $5,6,8,9,11$ as $(132,132,330,110,24)/729$. Distances above eleven have empty fibers.

Set the deficit to zero off support and to $1-729|ψ(x)|^2$ on support. It lies in $[0,1)$, and its sum over any cylinder of depth $j\le5$ equals the support count there minus $3^{6-j}$. A positive sum is at least one, so a cylinder with a positive-deficit word contains another such word. A differing site gives two disjoint subcylinders, each with a positive-deficit word. Induction gives total deficit at least $2^5$ at the root whenever positive. The root sum is the support size minus 729.

## Purity and rank

The real subspace of Hermitian arrays inherits the Hilbert–Schmidt inner product. The basis extends the identity divided by its norm. Multiplication by $\sqrt d$ gives the convention normalized by $1/d$. Evaluating the expansion of two Hermitian test arrays with coefficients $1$ and $i$ gives the completeness relation. Removing the identity gives the traceless kernel $dS-I$, where $I_{xyzw}=δ_{xy}δ_{zw}$ and $S_{xyzw}=δ_{xw}δ_{yz}$.

For $Q=MM^*$ the contraction of $Q_{xy}Q_{zw}$ with a Gram kernel $\sum_a F_a(x,y)\overline{F_a(w,z)}$ is nonnegative. The other two index pairings give sums of squared magnitudes after expanding $M$ and summing over the two independent column indices. For a supplied factor this avoids a spectral square root. The additional PSD theorem uses the positive square root to obtain a factor. Symmetrizing or antisymmetrizing pairs gives a Gram representation of $I\pm S$ in the swap pairing. Products preserve all three Gram representations.

A sector selects $dS-I$ on its marked sites and $I$ elsewhere. Summing sectors replaces every factor by $dS$, hence gives the dimension times purity. The empty sector is squared trace. For a low-weight nonempty sector, fix the second pair of indices. The first pair defines an observable supported on the marked sites with at least one trace-zero factor, or the whole kernel vanishes. The local expectation identity kills this term. The binary lift tensors each bit observable with the identity on the discarded register.

Expanding the two other positive pairings and grouping by the intersection size of the two marked sets gives the Krawtchouk rows. On binary sites the shadow transform differs by a sign $(-1)^j$ in column $j$. For an additional site of dimension $l$ the two rows of the local transforms are $(1,1),(l^2-1,-1)$ and $(l-1,-1),(l+1,1)$. The joint index is $2j+t$ with $t$ the last-site flag. Only the columns 1 through 9 are eliminated for the joint relaxation. The four binary and two joint duals are checked as integer inequalities in `Dual.lean`. The bound on each unknown nonnegative column is sufficient even with slack in column 7 of C051 and in J047 columns 10, 13, 14, 17, 18 and 21 (odd total weight $j+t$).

The rank lemma diagonalizes the Hermitian matrix, restricts Cauchy–Schwarz to its nonzero eigenvalues, and uses rank monotonicity under multiplication. For unit trace this gives $1\le\operatorname{rank}(M)\operatorname{Tr}(Q^2)$. The scaled conditional state also uses a rank bound for scalar multiplication.

## Last-site conditioning

The retained full six-level site can be tested together with four binary observables because their lifts occupy at most five original sites. The other ten trits are traced out. Extending a two-dimensional observable by zero to the other four letters preserves its trace. This tests the compression of the density to the two letters with the chosen trit. The trace of that compression is one third. Multiplication by three normalizes the conditional density. The inverse factor gives the Born probability for every outcome. The change between ten bits plus a final bit and a function on eleven positions is a bijection.

The conditional implications leave both `ExistsAME 11 3` and `ExistsAME 11 6` open. The shell vector tests the linear system only. No AME realization of that vector is asserted.
