# When does an equality test suffice?

*An informal proof of [the complete classification](Challenge.lean). The [README](README.md) gives the exact Lean statement and verification command.*

Suppose a program can tell whether two members of an infinite family of λ-terms are equal. Can it give each member a different natural number? Can it reconstruct a fixed copy of a member, however that member was presented?

If another program lists the family, there is a natural answer to both questions: **use the position of the first match**. Without a list, both implications can fail. We will see two different reasons for failure: sometimes one can read a number but cannot reconstruct the term, and sometimes one can compare two terms but cannot even assign them distinct numbers.

## The statement

Work in the pure untyped λ-calculus. Write $`M =_\beta N`$ for β-conversion, with no η-rule, and $`M \succ_h N`$ for zero or more head reductions. Put

```math
I=\lambda x.x,\qquad T=\lambda x y.x,\qquad F=\lambda x y.y,
\qquad c_n=\lambda f x.f^n x.
```

A **normal family** $`d=(d_n)_{n\in\mathbb N}`$ consists of pairwise distinct closed β-normal terms, up to renaming bound variables. By Church–Rosser, $`d_m=_\beta d_n`$ exactly when $m=n$. We need no program for the map $n\mapsto d_n$. Write $V$ for the set of closed terms convertible to some $d_n$.

Consider four properties, in this order. Each asks for **one closed program for the whole family**.

| Bit | Property | What the program must do |
|:---:|---|---|
| $S$ | Proper storage | Deliver a fixed closed representative of each member by head reduction, as specified below. |
| $P$ | Separability | $`L\,d_n =_\beta c_{\ell(n)}`$ for some injection $\ell:\mathbb N\to\mathbb N$. The labels need not be consecutive. |
| $D$ | Church δ | $`\Delta\,d_m\,d_n`$ is convertible to $T$ if $m=n$ and to $F$ otherwise. |
| $E$ | λ-enumerability | The outputs $`G\,c_k`$ belong to $V$ and meet every β-class in $V$. Repetitions are allowed. |

The equations for $P$ and $D$ extend from the representatives to all of $V$ by congruence. For $S$ the precise order of quantifiers matters. There must be a closed $O$ such that for each $n$ we can **first** fix a closed $`\tau_n=_\beta d_n`$ and **then** require

```math
O\,\theta\,f \succ_h f\,\tau_n
\qquad\text{for every }\theta=_\beta d_n\text{ and every }f\text{ fresh for }\theta.
```

Here $\theta$ may be open. The output $\tau_n$ need not be normal, but it must be the same syntax every time. For example, $`\lambda x f.f\,x`$ fails: it hands over $\theta$ itself, and once $f$ is at the head no head step can change its argument. Taking $d_n$ and $`I\,d_n`$ as inputs already gives two different outputs.

**Classification.** A proposed profile $(s,p,\delta,e)$ records which of $S,P,D,E$ hold for the same family, with `1` for true and `0` for false. It occurs if and only if

```math
(s\Rightarrow p)\quad\land\quad(p\Rightarrow\delta)\quad\land\quad
((e\land\delta)\Rightarrow s).
```

Proper storage is also equivalent both to Krivine storage and to quotation of the normal forms. For adequacy, the answer depends on which order is meant:

- The **set** $V$ admits an adequate enumeration exactly when $S\land E$ holds.
- For a **numeral system**, adequacy in the **given order** is equivalent to $S$, and also to $D$. In fact, a successor and storage already give both a predecessor and a zero test.

Sections 1–3 prove the implications. The [six-row table](#4-why-only-six-profiles-remain) shows exactly what remains to be constructed, and [the witnesses](#5-the-witnesses) prove that each row occurs. We use the previously proved [reader](Submission/KReader.lean) and [guard simulations](Submission/Blind.lean) as lemmas, explaining what each contributes.

## 1. From storage to names, and from names to equality

### Three ways to recover a term

**Krivine storage** allows a possibly open template $`\tau_n=_\beta d_n`$, with this conversion required *before* substitution. For each presentation and each $f$ fresh for both presentation and template, we require $`O\,\theta\,f\succ_h f\,(\sigma\tau_n)`$ for some substitution $\sigma$. Its images may contain $f$. **Quotation** asks instead for a closed $Q$ with

```math
Q\,\theta =_\beta \ulcorner d_n\urcorner\qquad(\theta=_\beta d_n),
```

where the right side is the [Church-encoded de Bruijn syntax tree](Support/TronciQuote.lean#L127) of the normal form. It is not the syntax of the input.

Proper storage gives Krivine storage by the identity substitution. For the reverse route we use two lemmas.

**Reader lemma.** Given a closed Krivine operator $O$, there is a single λ-program that takes any closed normal term stored by $O$ and returns its syntax as data.

The difficulty is that some of the delivered syntax may depend on the input. For example, the template $`(\lambda z.d_n)\,y`$ reduces to $d_n$ even before we substitute for $y$. An instance can put a divergent computation in that unused slot. The [reader proof](../tronci_krivine_storage_implies_adequacy/README.md#1-identify-what-can-be-erased) compares two marked presentations of the same term. Their outputs must be instances of a common template. The comparison identifies parts that can be replaced by holes without changing the closed normal form. A second storage call on the resulting open presentation justifies a search for a sufficient bound on the number of pending arguments. The reader then extracts partial syntax and normalizes it lazily, without forcing the holes.

Crucially, the program depends only on $O$. The templates and the marked computations certify the program; they are not additional inputs. [Re-encoding](Submission/Recode.lean) its answer gives the required syntax tree on each $d_n$, and congruence gives the equation on every $`\theta=_\beta d_n`$.

**Reconstruction lemma.** A [continuation-passing traversal](Submission/StoreTree.lean) of any presentation of $\ulcorner t\urcorner$ delivers a fixed closed program for $t$. To see what is fixed, let $B_t$ be an environment interpreter built from the tree. Its defining behavior is

```math
\begin{aligned}
 B_{\mathrm{var}(i)}\,\rho & =_\beta \operatorname{lookup}(\rho,i),\\
 B_{u\,v}\,\rho & =_\beta (B_u\,\rho)\,(B_v\,\rho),\\
 B_{\lambda u}\,\rho & =_\beta \lambda x.B_u\,(\operatorname{cons}\,x\,\rho).
\end{aligned}
```

Here $\rho$ is a list of values, with the most recently bound value at index zero. Adding $x$ at the front makes index zero refer to $x$ and shifts all previous entries by one. Thus [induction on the tree](Submission/Environment.lean) shows that the interpreter substitutes the entries of $\rho$ for the free indices of $t$. Thus $`B_t\,I=_\beta t`$ for closed $t$. The operational part of the lemma is stronger: the traversal builds $B_t$ out of its **own** fixed constructors, storing even the Church index at a variable node. It delivers $`f\,(B_t\,I)`$ by head reduction, not just a convertible answer. Applying it to $`Q\,\theta`$ therefore gives proper storage with $`\tau_n=B_{d_n}\,I`$.

This proves the [three-way equivalence](Submission/StorageEquivalences.lean) of **existence**. The new proper operator need not be the original Krivine operator.

### Numbering the syntax trees

Fold a quotation into a Church numeral using the following [numerical code](Submission/QuotationImpliesSeparable.lean#L77):

```math
\begin{aligned}
 b(\mathrm{var}(i)) &= 3i,\\
 b(\lambda u) &= 3b(u)+1,\\
 b(u\,v) &= 3\cdot 2^{b(u)}(2b(v)+1)+2.
\end{aligned}
```

The residue modulo three recovers the outer constructor. In the application case the exponent of two and the odd factor recover the ordered pair of child codes. Induction gives injectivity. All three operations are Church-definable; for example, double the odd factor $b(u)$ times. The labels $b(d_n)$ separate the family, so $S\Rightarrow P$.

Now given **any** separator $L$, take

```math
\Delta=\lambda x y.\operatorname{Eq}\,(L\,x)\,(L\,y).
```

[Church equality](Submission/Delta.lean) tests whether both truncated differences are zero. Injectivity of the labels proves $P\Rightarrow D$. Neither step required an enumeration.

## 2. What an enumeration buys us

Suppose $G$ enumerates the family and $\Delta$ discriminates it. Search the list starting at zero. On input $d_n$, stop at

```math
 j(n)=\min\{k:G\,c_k=_\beta d_n\}.
```

This is an actual λ-program, not an appeal to decidability of β-conversion. A fixed-point combinator gives a loop with the equation

```math
 H\,x\,k =_\beta \Delta\,(G\,k)\,x\;k\;\bigl(H\,x\,(\operatorname{succ}\,k)\bigr).
```

Here $k$ is a Church counter and the boolean chooses between the counter and the recursive call. Every output of $G$ represents a member of the family, so every comparison is in the domain of $\Delta$. Every class occurs, so a match exists. Induction on the distance to the first match proves that $`J=\lambda x.H\,x\,c_0`$ satisfies

```math
 J\,d_n=_\beta c_{j(n)},\qquad G\,c_{j(n)}=_\beta d_n.
```

The second equation makes $j$ injective. Thus [first-hit search](Submission/FirstHit.lean#L183) already gives a separator. To obtain *storage*, one more step is essential: $`f\,(G\,(J\,\theta))`$ would still contain the original presentation.

Use [Church storage](Submission/Church.lean) on the index. In step-first notation there is a closed operator $C$ with fixed closed representatives $`r_k=_\beta c_k`$ such that

```math
 u=_\beta c_k\quad\Longrightarrow\quad C\,u\,K\succ_h K\,r_k.
```

To see the mechanism, let $s$ be Church successor and use the accumulator step $`W=\lambda h y.h\,(s\,y)`$. For a literal numeral,

```math
 c_k\,W\,K\,c_0 \succ_h (W^k K)\,c_0 \succ_h K\,(s^k c_0).
```

Each exposed $W$ puts one more copy of $s$ around the untouched seed. The Church storage lemma proves this for **arbitrary presentations**, using [head factorization](Submission/Standard.lean) to expose the steps one at a time. The arbitrary continuation $K$ is allowed by [substitution for a fresh variable](Support/Tronci.lean#L389). Lean uses Nour's base-first numerals internally and [swaps the arguments](Support/StatmanBarendregt.lean#L117) on entry and exit. Now put

```math
\begin{aligned}
 O &= \lambda x f.C\,(J\,x)\,(\lambda u.f\,(G\,u)),\\
 O\,\theta\,f &\succ_h (\lambda u.f\,(G\,u))\,r_{j(n)}
                \succ_h f\,(G\,r_{j(n)}).
\end{aligned}
```

Indeed $`J\,\theta=_\beta J\,d_n`$ by congruence, even for open $\theta$. The syntax $`G\,r_{j(n)}`$ is now independent of $\theta$, closed, and convertible to $d_n$. There is no need to run $G$ inside the final argument. This [proves](Submission/StorageBridge.lean) $E\land D\Rightarrow S$.

## 3. Two notions of adequacy

### An order on the set

An adequate enumeration of $V$ consists of closed $a,s,z,p$ such that the sequence $v_n=s^n a$ meets exactly the classes of $V$ and

```math
 z\,v_0=_\beta T,\qquad z\,v_{n+1}=_\beta F,\qquad p\,v_{n+1}=_\beta v_n.
```

No equation is imposed on $`p\,v_0`$. The iterates are distinct modulo β: if $`v_m=_\beta v_n`$ with $`m<n`$, apply $p$ exactly $m$ times, then $z$, contradicting $`T\ne_\beta F`$.

**Necessity.** The term $`\lambda k.k\,s\,a`$ enumerates the iterates. A [recursive counter](Submission/CountDown.lean) with equation

```math
 N\,x=_\beta z\,x\;c_0\;\bigl(\operatorname{succ}\,(N\,(p\,x))\bigr)
```

returns $c_n$ on $v_n$, by induction. It therefore labels each class of $V$ uniquely. We have $E$ and $P$, hence $D$ and then $S$.

**Sufficiency.** Suppose $S$ and $E$. Obtain $\Delta$ from §1 and $J$ from §2. To remove repeats, keep exactly the positions passing the test

```math
 \operatorname{Eq}\,\bigl(J\,(G\,c_k)\bigr)\,c_k.
```

For example, a list beginning $a,b,a,c$ keeps positions $0,1,3$: the second $a$ is rejected because its first position is $0$. There is exactly one kept position per class and infinitely many classes.

Order the classes by their kept positions. Given a member, compute its position with $J$, move one step, then [scan](Submission/Scan.lean) until the next kept position and return the output of $G$ there. Scanning forward always terminates. Scanning backward terminates whenever a predecessor is required: each noninitial class has an earlier kept position. Use $`G\,c_0`$ as the initial term and $`\Delta\,(G\,c_0)`$ as zero test. The resulting iterates visit all classes in this order. Hence

```math
 V\text{ admits an adequate enumeration}\quad\Longleftrightarrow\quad S\land E.
```

### The order we were given

Now suppose a closed $s$ satisfies $`s\,d_n=_\beta d_{n+1}`$. With storage we have a discriminator, so $`\Delta\,d_0`$ tests zero. For a predecessor use the following [search](Submission/Predecessor.lean):

```math
 R\,x\,y=_\beta \Delta\,(s\,y)\,x\;y\;\bigl(R\,x\,(s\,y)\bigr),
 \qquad p=\lambda x.R\,x\,d_0.
```

On $d_{n+1}$ the first hit occurs at $`y=_\beta d_n`$. We compare the **successor** of the current term and return the **current** term. This proves the successor-only clause without assuming a zero test.

A numeral system already has successor and zero test. Its adequacy asks for a predecessor **in this same order**. If one exists, the counter above works on the $d_n$ themselves. Compare its answers to obtain $D$. In the other direction, $`\lambda k.k\,s\,d_0`$ enumerates the given order, so $D$ gives $S$ by §2, and storage gives the predecessor just constructed. Thus

```math
 \text{given-order adequacy}\quad\Longleftrightarrow\quad S
 \quad\Longleftrightarrow\quad D.
```

In particular, we never infer given-order adequacy just from the existence of *some* adequate reordering.

## 4. Why only six profiles remain

The chain $S\Rightarrow P\Rightarrow D$ permits only `000`, `001`, `011`, `111` for the first three bits. In the middle two cases $D$ holds but $S$ fails, so §2 forces $E$ to fail. This leaves the following list. The last column gives the facts we must prove about each example; the implications force every other bit.

| $`S\,P\,D\,E`$ | Family | Decisive facts |
|:---:|---|---|
| `1111` | Church numerals | $S$, $E$ |
| `1110` | A diagonal Church subfamily | $S$, $\neg E$ |
| `0110` | A visible index with a hidden choice | $P$, $\neg S$ |
| `0010` | Locks and keys | $D$, $\neg P$ |
| `0001` | Nour's padded identities with a zero flag | $E$, $\neg D$ |
| `0000` | A tagged union | $\neg D$, $\neg E$ |

We still have to realize the rows. In the diagonal arguments we list the closed λ-terms externally, which is possible because their syntax is countable. **The selections we make from that list need not be λ-definable.** The programs asserted by the positive bits must be.

## 5. The witnesses

### 1111 and 1110 — storing a subfamily need not enumerate it

The Church numerals have Church storage and are enumerated by $I$ in the convention $c_n$ above. Storage restricts to any subfamily: keep the operator and the representatives at the selected indices.

List candidate enumerators $G_0,G_1,\ldots$. In row $i$ select exactly one member of the pair $c_{2i},c_{2i+1}$:

```math
 b_i=\begin{cases}
 c_{2i+1} & \text{if some }G_i\,c_k=_\beta c_{2i},\\
 c_{2i} & \text{otherwise}.
 \end{cases}
```

If $G_i$ ever outputs the even class, we have excluded that class from the entire family. If it never does, we have included a class it misses. Either way it fails. Disjoint rows ensure distinctness. This [diagonal subfamily](Submission/StorageWithoutEnumeration.lean) has $S$ but not $E$.

### 0110 — a readable index need not determine a storable term

Write $`\langle u,v\rangle=\lambda k.k\,u\,v`$, with $k$ fresh. In row $i$ offer the two terms

```math
 t_i=\langle c_i,\lambda x.x\rangle,\qquad
 t'_i=\langle c_i,\lambda x y.x\,y\rangle.
```

Whichever we select, $`\lambda t.t\,T`$ returns $c_i$. The two options are η-equivalent but **distinct β-normal forms**.

Why must a proposed storage operator miss at least one option? Suppose it stores both. Run it on $t'_i$ and on two presentations of $t_i$ obtained by replacing its second component by

```math
 \lambda x.(\lambda z.x)\,T,\qquad \lambda x.(\lambda z.x)\,F.
```

The [marked-run argument](Submission/EtaStorage.lean) follows the computation on the expanded term in the other two runs. When the expansion $`\lambda y.u\,y`$ consumes an argument, the other runs discard their dummy $T$ or $F$ instead, leaving the same application pattern. Ordinary substitution preserves this correspondence, even when it copies a mark. At the final continuation the two marked outputs must agree literally, since both inputs present $t_i$. No mark can survive: it would still contain $T$ on one side and $F$ on the other. The expanded run therefore has the very same output. It cannot be convertible to both $t_i$ and $t'_i$.

For candidate $O_i$ choose a term it misses in row $i$. [First projection](Submission/SeparableWithoutStorage.lean) still separates the selection, while every operator fails somewhere.

### 0010 — equality without numerical labels

A **vertex** is a pair $(M,N)$ of closed normal terms with $`M\,N=_\beta T`$. Think of a lock and its key. Two vertices are adjacent when both crossed applications return $F$:

```math
 \begin{array}{c|cc}
       & N & N' \\ \hline
 M     & T & F  \\
 M'    & F & T
 \end{array}
```

We use the [no-colouring lemma](Submission/Unpaintable.lean): **no closed program returns a Church numeral on every vertex and gives different numerals to the ends of every edge**. An explanation of this lemma follows in the [last section](#6-why-the-locks-defeat-a-colouring).

List candidate separators $L_i$. Reserve two slots for each $i$ and test the program

```math
 \lambda M N.L_i\,\langle c_{2i},M,N\rangle,
 \qquad \langle t,M,N\rangle=\lambda k.k\,t\,M\,N.
```

If it fails to be numeric on some vertex, put that vertex in the first slot with tag $2i$ and use the same vertex with tag $2i+1$ as filler. Otherwise the lemma supplies an edge with equal labels. Put its endpoints in the two slots with the **same** tag $2i$. In either case $L_i$ fails to separate the chosen terms.

Yet one program discriminates the entire family. Compare the tags. If different, return $F$. If equal, apply the first lock to the second key. On a single entry the result is $T$; for two different entries sharing a tag it is $F$ by the edge condition. This also proves distinctness. All triples are closed normal forms. The test never needs to evaluate a crossed application between unrelated vertices, which might diverge. This is the point of the [two-slot construction](Submission/HandshakeDiagonal.lean).

### 0001 — adding a binder is easy, restoring the flag is not

Put $p_0=I$ and $p_{n+1}=\lambda z.p_n$ with $z$ unused. Take [Nour's family](Submission/NonadequateNumeralSystem.lean)

```math
 a_0=\langle T,p_0\rangle,\qquad a_{n+1}=\langle F,p_{n+1}\rangle.
```

The binder counts distinguish the closed normal forms. A zero test and successor are

```math
 z=\lambda t.t\,T,\qquad s=\lambda t.\langle F,\lambda w.t\,F\rangle.
```

Thus $E$ holds by iteration. A predecessor $p$ would let us recognize **one** among the positive numerals. For distinct free variables $x,y$ the context

```math
 C[u]=z\,(p\,\langle F,u\rangle)\,x\,y
```

would give $`C[p_1]=_\beta x`$ and $`C[p_{n+2}]=_\beta y`$ for every $n$.

By [head factorization](Submission/Standard.lean), conversion to the bare variable $x$ gives a successful spine computation. Follow that computation at $p_1$ with the hole left open. Until the hole itself is demanded at the head, every step works for any filling. If the computation reaches $x$ without demanding the hole, it also gives $x$ at $p_2$. Otherwise it demands the hole with some finite number $k$ of pending arguments. Fill it with $p_{k+2}$. That term discards all $k$ arguments and leaves $p_2$, not $y$. Both cases contradict the proposed test. The [spine argument](Submission/Nour.lean) is valid even if earlier steps duplicated the hole.

There is no predecessor. Since this is a numeral system, §3 rules out $D$.

### 0000 — combine the two failures without losing either

Use $a$ from `0001` and $b$ from `1110`. Define

```math
 u_{2n}=\langle T,a_n\rangle,\qquad u_{2n+1}=\langle F,b_n\rangle.
```

The tags distinguish the sides even if the payloads overlap. Within each side injectivity is inherited, and pairing preserves closedness and normality. Two simple programs now finish the argument.

- If $\Delta$ discriminated $u$, then $`\lambda x y.\Delta\,\langle T,x\rangle\,\langle T,y\rangle`$ would discriminate $a$.
- If $G$ enumerated $u$, then $`\lambda k.G\,k\,(\lambda t y.t\,b_0\,y)`$ would enumerate $b$. Every left output becomes $b_0$; every right output keeps its payload. Thus there are no extraneous classes and every $b_n$ is still hit.

The second program never has to filter an infinite list. It simply uses the permission to repeat an output. This [tagged union](Submission/TaggedUnion.lean) realizes the last profile.

For each permitted assignment we have now produced a **single** normal family with all four requested truth values. Together with §§1–3 this proves every clause of [the capstone](Submission/CompleteClassification.lean), subject to the supporting lemmas identified above.

## 6. Why the locks defeat a colouring

Here is the argument behind the least elementary witness. The key is to **first obtain equal labels, then change the locks**. Trying to obtain distinct locks and equal labels in one step would require controlling a program on inputs that change together.

Suppose a closed $A$ gives each vertex a Church numeral and separates adjacent vertices. Set $`B=\lambda x.x\,I\,T`$. The [guard construction](Submission/LockRun.lean) gives keys $q_0=I$ and $q_{n+1}$ such that

```math
 q_r\,I=_\beta I,\qquad q_r\,h=_\beta h\,u_1\cdots u_r
```

for suitable arguments that may depend on $h$. Call $r$ the excess of the key. The common lock $B$ accepts every key. The [first guard lemma](Submission/Blind.lean) says that in any fixed context returning a numeral at $I$, sufficiently large guards, **if they return a numeral in that context**, return the same one. Apply it to $`A\,B\,[\;]`$. Since every pair here is a vertex, totality supplies the missing convergence. Fix $d>0$ with

```math
 A\,B\,q_0=_\beta A\,B\,q_d=_\beta c_k.
```

For each fixed excess $r$ the [adjustable locks](Submission/Interlock.lean) $M_{r,m,U}$, with $m\ge r$ and $U$ closed normal, have three properties:

1. They are closed normal and accept $q_r$ for every $U$.
2. Once $m$ is sufficiently large, $`A\,M_{r,m,U}\,q_r=_\beta A\,B\,q_r`$ for every such $U$.
3. If $s\ne r$ and $s\le m$, setting $U=\lambda x_1\ldots x_{m+s+3}.F$ makes $`M_{r,m,U}\,q_s=_\beta F`$.

For the [first](Submission/LockRun.lean) and [third](Submission/LockMiss.lean) properties, the lock discards $m$ arguments before selecting the next one. After the key's $s$ arguments come $m-r$ copies of $U$, a distinguished argument, and $m$ more copies of $U$. The distinguished argument is selected exactly when $s=r$. Otherwise the selected $U$ receives $m+s+3$ arguments, counting the remaining arguments and the final continuation of the test. The displayed choice discards exactly those arguments.

For [property 2](Submission/Unpaintable.lean), the construction gives a context $`C_r[\;]`$ taking $I$ to the common lock $B$ and a second kind of guard of width $m$ to $`M_{r,m,U_m}`$ for one particular padding $U_m$, all modulo β. Apply the second guard lemma to the **fixed** context $`A\,(C_r[\;])\,q_r`$. As with the first guard, the two answers must be numerical because the corresponding pairs are vertices. Hence for all sufficiently large $m$ the new lock with that padding has the old label.

To see why the padding can now vary freely, compare the proposed label with the old one by Church equality and apply the boolean to two fresh variables. This observation must return a bare variable for **every** closed normal padding, by property 1 and totality. It cannot demand the padding at the head with a fixed finite stack: a padding with more unused binders would leave a λ instead. As in the padded-identity argument, the answer must therefore be independent of the padding. The [two guard simulations](../sb_delta_without_separation/README.md#2-find-two-keys-with-the-same-label-at-a-common-lock) are the technical inputs here; neither asserts termination of arbitrary programs.

Now choose one $m\ge d$ beyond the two stability thresholds for $r=0,d$. For the first lock choose padding that rejects $q_d$; for the other choose padding that rejects $q_0$. The two vertices still have label $c_k$ by property 2, but their crossed applications both give $F$. This is a monochromatic edge, a contradiction.

---

**Scope.** [Statman and Barendregt, Theorem 20](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L414) assumes an infinite recursively enumerable β-closed set. Here we restrict to families with closed normal representatives and make the λ-term side of [Lemma 11](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L237) an explicit property. The non-enumerable rows therefore do not contradict that theorem. The storage comparisons and the six-profile classification are project results. For the distinction between the two orders see [Definition 9](../sources/statman-barendregt-2005-bohm-delta-numerals.txt#L219) and [Nour, §3.1](../sources/nour-arxiv-0905.0574.txt#L240).
