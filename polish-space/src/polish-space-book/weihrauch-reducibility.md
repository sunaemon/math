# Weihrauch Reducibility {#sec:weihrauch-reducibility}

<!-- formalization: skip-begin (chapter prerequisites and learning goals) -->

The prerequisites are represented maps and paired names from §{sec:type-two-lambda-realizers} and
§{sec:tte-represented-constructions}. No measure, randomness, or effective ordinal theory is required. This
chapter defines reductions between multivalued problems and explains how one solver call, together with
computable preprocessing and postprocessing, supplies another solver. By the end, readers should be able to
identify the input representation, the permitted solutions, and the information available to the
postprocessor. We compare the degrees of several representative problems and leave the full lattice theory
to the cited literature.

<!-- formalization: skip-end -->

## Problems and Reductions {#sec:tte-weihrauch-reducibility}

\begin{mathmeta}
  \vars{p}{Name}
\end{mathmeta}
\termref{Weihrauch reducibility}
\index{reducibility!Weihrauch}

<!-- formalization: skip (conceptual comparison among reducibility notions) -->
\termuse{Wadge reducibility} compares sets by continuous preimages, and \termuse{Borel reducibility} compares
classification problems by Borel transformations. **\termdefine{Weihrauch reducibility}** is the corresponding
comparison notion for computational problems. It is central in modern computable analysis because many theorems are not
single-valued functions but multivalued tasks: given input data satisfying a hypothesis, output some object whose
existence is guaranteed by a theorem.

A \termdefineas{Weihrauch problem}{problem} from $\mathbf X$ to $\mathbf Y$ is specified by a domain
$\DomainOf{F}\IncludedIn X$ and a nonempty set $F(x)\IncludedIn Y$ of admissible solutions for every
$x\in\DomainOf{F}$. A
\termdefineas{Weihrauch realizer}{realizer} of $F$ is a partial function
$$\PartialFunctionMap{\Phi}{\BaireSpace}{\BaireSpace}$$
such that, whenever $p$ names $x\in \DomainOf{F}$, the output $\Phi(p)$ names some element of $F(x)$.

\begin{mathmeta}
  \define{WeihrauchReducesTo}
\end{mathmeta}

For problems $F$ from $\mathbf X$ to $\mathbf Y$ and $G$ from $\mathbf U$ to $\mathbf V$, write
$$F\WeihrauchReducesTo G$$
if there are computable partial operators
$$
\PartialFunctionMap{K}{\BaireSpace}{\BaireSpace}
\qquad\text{and}\qquad
\PartialFunctionMap{H}{\BaireSpace}{\BaireSpace}
$$
such that, for every realizer $\Gamma$ of $G$, the map
$$p\longmapsto H\bigl(\NamePair{p}{\Gamma(K(p))}\bigr)$$
is a realizer of $F$. The operator $K$ preprocesses an instance of $F$ into an instance of $G$; a single call to a
solver for $G$ supplies one solution; the pairing code lets the unary operator $H$ postprocess the original input
together with that solution into a solution of the original problem.

<!-- formalization: skip (editorial notation distinction) -->
The roman subscript in $\WeihrauchReducesTo$ distinguishes Weihrauch reducibility from the italic subscript in the Wadge
relation $\le_W$ of §{sec:wadge-reducibility}. The two relations compare different kinds of objects.

<!-- formalization: skip-begin (survey table and external Weihrauch landmarks) -->
This makes \termuse{Weihrauch reducibility} a formal calculus of uniform theorem use:

| reducibility | objects compared | allowed translator |
|--------------|------------------|--------------------|
| Wadge | subsets of Polish spaces | continuous preimage |
| Borel | equivalence relations / classification problems | Borel reduction |
| Weihrauch | computational tasks on represented spaces | computable pre- and postprocessing with one oracle call |

We compare closed choice on the natural numbers, choice on two points, and the limit problem. The
intermediate value theorem, the maximum theorem on compact intervals, and weak König's lemma can be represented as
multivalued maps and then compared by $\WeihrauchReducesTo$. Weihrauch equivalence means that each problem reduces
uniformly to the other. Whether either problem is noncomputable is a separate question.
<!-- formalization: skip-end -->

\begin{mathmeta}
  \define{StrongWeihrauchReducesTo}
\end{mathmeta}

There is also a strong version $F\StrongWeihrauchReducesTo G$ in which the postprocessor may not reuse the
original input after
the call to $G$: its output has the form $H(\Gamma(K(p)))$. Strong reducibility is useful when one wants the oracle call
to contain all information passed from the instance to the solution. The ordinary version $\WeihrauchReducesTo$ is more
flexible and is the default comparison in the Weihrauch lattice [@BrattkaGherardiPauly2021].

\begin{example*}[Why the original input matters]
On $\BaireSpace$ with its identity representation, let $I(p)=p$ and let $c(p)$ be the all-zero name.
Then $I\WeihrauchReducesTo c$, but $I\not\StrongWeihrauchReducesTo c$.
\end{example*}

\begin{proof}[Proof]
Take $K(p)=p$ and $H(r)=\NameProjection{1}{r}$. The identity and projection programs return $p$ regardless
of the answer. For a strong reduction, choose the solver that always returns the all-zero name.
The postprocessor receives the same name on the constant zero and constant one inputs. It cannot copy both.
\end{proof}

## Worked Example: LPO and Natural-Number Closed Choice {#sec:weihrauch-lpo-choice}

\begin{mathmeta}
  \define{LimitedOmniscienceProblem,NaturalChoiceSet,ClosedChoiceNaturals}
  \vars{a,p,q}{Name}
  \vars{i,k,m,n,N,s,t}{Nat}
\end{mathmeta}

Name a natural number by the first coordinate of a Baire name: $\delta_{\NN}(q):=q(0)$. A
\termdefineas{negative name of a subset of the natural numbers}{negative name} $a\in\BaireSpace$ describes the set
$$\NaturalChoiceSet{a}:=\{m\in\NN:\forall s\in\NN,\ a(s)\ne m+1\}.$$
An entry $m+1$ excludes $m$, while entry $0$ excludes nothing. Repetitions and empty stages are allowed.
Every subset of discrete $\NN$ is closed, so this is a negative representation of closed subsets.

The \termdefine{limited principle of omniscience problem} $\LimitedOmniscienceProblem$ asks whether an input name
has a nonzero coordinate:
$$\LimitedOmniscienceProblem(p)=
\begin{cases}
0,&\CaseIf{\forall k\in\NN,\ p(k)=0},\\
1,&\CaseIf{\exists k\in\NN,\ p(k)\ne0}.
\end{cases}$$
The output natural number uses $\delta_{\NN}$. The problem
\termdefine{closed choice on the natural numbers}, denoted by $\ClosedChoiceNaturals$, takes a negative name $a$
with $\NaturalChoiceSet{a}\ne\emptyset$ and permits any output in $\NaturalChoiceSet{a}$, again named by
$\delta_{\NN}$.

\begin{theorem*}[A concrete strong Weihrauch reduction]
$$\LimitedOmniscienceProblem\StrongWeihrauchReducesTo\ClosedChoiceNaturals.$$
The preprocessing and postprocessing below are total lambda-computable operators on names.
\end{theorem*}

\begin{proof}[Proof]
\emph{Preprocessing.} Decode a stage as $s=\NatPair{t}{k}$ and define the negative name $K(p)$ by
$$K(p)(\NatPair{t}{k})=
\begin{cases}
k+2,&\CaseIf{t=0\text{ and }p(k)=0},\\
1,&\CaseIf{t=1\text{ and }p(k)\ne0},\\
0,&\CaseOtherwise.
\end{cases}$$
The two rows have different jobs. Row $0$ excludes $k+1$ exactly when $p(k)=0$.
Row $1$ excludes $0$ as soon as any nonzero input coordinate is found. Hence
$$\NaturalChoiceSet{K(p)}=
\begin{cases}
\{0\},&\CaseIf{\forall k\in\NN,\ p(k)=0},\\
\{k+1:k\in\NN,\ p(k)\ne0\},&\CaseIf{\exists k\in\NN,\ p(k)\ne0}.
\end{cases}$$

Indeed, only the $t=1$ row can exclude $0$, and only the stage $\NatPair{0}{k}$ can exclude $k+1$.
The displayed set is nonempty in both cases. Thus $K$ always supplies a valid instance of $\ClosedChoiceNaturals$
without first deciding which case holds.

\emph{One oracle call and postprocessing.} Let $\Gamma$ be any realizer of $\ClosedChoiceNaturals$ and put
$q:=\Gamma(K(p))$. The natural number $m:=q(0)$ belongs to $\NaturalChoiceSet{K(p)}$.
Define a constant output name by
$$H(q)(n):=\begin{cases}0,&\CaseIf{q(0)=0},\\1,&\CaseIf{q(0)\ne0}.\end{cases}$$
If $m=0$, every coordinate of $p$ is zero. If $m>0$, write $m=k+1$; then $p(k)\ne0$.
Consequently $\delta_{\NN}(H(q))=\LimitedOmniscienceProblem(p)$ for every permitted choice returned by $\Gamma$.
The postprocessor uses only the oracle's answer, so this is a strong reduction.

\begin{mathmeta}
  \forward{LambdaEqual,LambdaZeroTest,LambdaNumericProjection,LambdaAdd,ChurchNumeral}
\end{mathmeta}

\emph{Closed lambda programs.} The numerical projections, equality test, addition, and zero test are the
closed terms of §{sec:lambda-basic-data}. For variables $o,z$, abbreviate
$$\begin{aligned}
&\LambdaTermName{tag}(z):=\LambdaNumericProjection{1}\,z,\\
&\LambdaTermName{index}(z):=\LambdaNumericProjection{2}\,z,\\
&\LambdaTermName{rowZero}(o,z):= \LambdaZeroTest\,(o( \LambdaTermName{index}(z)))\,( \LambdaAdd\,
\LambdaTermName{index}(z)\, \ChurchNumeral{2})\, \ChurchNumeral{0},\\
&\LambdaTermName{rowOne}(o,z):=\LambdaZeroTest\,(o(\LambdaTermName{index}(z)))\,\ChurchNumeral{0}\,\ChurchNumeral{1}.
\end{aligned}$$
Now put
$$\begin{aligned}
&\LambdaTermName{prepareChoice}:=\\
&\quad \lambdaab{o}{\lambdaab{z}{\begin{aligned}[t]
&\LambdaZeroTest\,\LambdaTermName{tag}(z)\,\LambdaTermName{rowZero}(o,z)\,
\bigl(\LambdaZeroTest\,(\LambdaEqual\,\LambdaTermName{tag}(z)\,\ChurchNumeral{1})\,
\ChurchNumeral{0}\,\\
&\quad \LambdaTermName{rowOne}(o,z)\bigr)
\end{aligned}}},\\
&\LambdaTermName{readChoice}:=\lambdaab{o}{\lambdaab{z}{
\LambdaZeroTest\,(o\ChurchNumeral{0})\,\ChurchNumeral{0}\,\ChurchNumeral{1}}}.
\end{aligned}$$
Expand $\LambdaTermName{tag}$, $\LambdaTermName{index}$, $\LambdaTermName{rowZero}$, $\LambdaTermName{rowOne}$ inside
these abstractions. The numerical routines are closed, and all remaining variables are
bound, so $\LambdaTermName{prepareChoice}$ and $\LambdaTermName{readChoice}$ are closed lambda terms.

Two outer beta steps expose each program body. On input $\ChurchNumeral{s}$ with $s= \NatPair{t}{k}$, the
numerical projections reduce
to $\ChurchNumeral{t}$ and $\ChurchNumeral{k}$, and the query to $o( \LambdaTermName{index}(
\ChurchNumeral{s}))$ returns $\ChurchNumeral{p(k)}$.
Zero testing then gives the stated values of $\LambdaTermName{rowZero}$ and $\LambdaTermName{rowOne}$. The outer
test selects row $0$ when $t=0$;
otherwise equality testing selects row $1$ exactly when $t=1$, and every other row returns zero.

For $\LambdaTermName{readChoice}$, the single query returns $\ChurchNumeral{q(0)}$, whose zero test returns the
required bit. Thus
$$\LambdaInputSteps{p}{\LambdaTermName{prepareChoice}\,o\,\ChurchNumeral{s}}{\ChurchNumeral{K(p)(s)}},\qquad
\LambdaInputSteps{q}{\LambdaTermName{readChoice}\,o\,\ChurchNumeral{n}}{\ChurchNumeral{H(q)(n)}}.$$
All these derivations are finite for arbitrary input names; the names need not themselves be computable.
Numerical-output uniqueness proves that these terms realize exactly the two specified operators.
\end{proof}

\begin{lemma*}[No computable LPO realizer]
The problem $\LimitedOmniscienceProblem$ has no lambda-computable realizer.
\end{lemma*}

\begin{proof}[Proof]
Suppose a closed lambda program realizes $\LimitedOmniscienceProblem$. On the all-zero input name, its computation
of output coordinate $0$ returns $\ChurchNumeral{0}$. Finite use in §{sec:type-two-lambda-continuity} gives a bound
$N$ such that every input agreeing at coordinates $i<N$ admits the same reduction to $\ChurchNumeral{0}$.
Change only coordinate $N$ to $1$. This new input still admits that reduction, but its required output coordinate
is $1$. The realizer must therefore also return $\ChurchNumeral{1}$, contradicting uniqueness of numerical outputs.
\end{proof}

The preprocessor can enumerate an exclusion once a finite query justifies it. It does not choose a member of
$\NaturalChoiceSet{K(p)}$. That choice is precisely what the oracle supplies. The postprocessor then reads the
answer
without using the original input, illustrating the additional restriction in a strong reduction.

## Two Choices and One Decision {#sec:weihrauch-separations}

\begin{mathmeta}
  \define{StrictWeihrauchReducesTo,WeihrauchEquivalent,TwoPointChoice,LesserOmniscienceProblem}
\end{mathmeta}

<!-- formalization: skip (notation for the two directions of a comparison) -->
Write $F\WeihrauchEquivalent G$ when both reductions hold. The equivalence class of a problem under this relation
is its \termdefine{Weihrauch degree}. Write $F\StrictWeihrauchReducesTo G$ when
$F\WeihrauchReducesTo G$ holds but $G\WeihrauchReducesTo F$ fails.

For \termdefine{closed choice on two points} $\TwoPointChoice$, use a pair of rows
$p=\NamePair{u}{v}$. A nonzero entry in $u$ excludes $0$, and one in $v$ excludes $1$.
At least one row must be identically zero. Return the index of any such row, named by the first
output coordinate. The \termdefine{lesser limited principle of omniscience problem}
$\LesserOmniscienceProblem$ restricts this input to at most one nonzero entry across both rows.
With no mark, both answers are legal.

\begin{theorem*}[Two-point choice and omniscience]
$$\TwoPointChoice\WeihrauchEquivalent\LesserOmniscienceProblem
\StrictWeihrauchReducesTo\LimitedOmniscienceProblem
\StrictWeihrauchReducesTo\ClosedChoiceNaturals.$$
Even $\LesserOmniscienceProblem$ has no computable realizer.
\end{theorem*}

\begin{proof}[Proof]
\emph{Removing repetitions.} The restricted problem reduces to two-point choice by the identity.
Conversely, keep only the first mark. At stage $n$, copy $p(n)$ if $\sum_{i<n}p(i)=0$ and return
$0$ otherwise. The numerical pairing codes two zeros by zero. All marks occur in the same row,
so this preserves exactly the legal answers. The recursion of §{sec:lambda-input-recursion}
starts at zero and adds the next query result at each step. Zero testing and multiplication by the
resulting bit implement the filter. Both reductions pass the answer through unchanged.

\emph{No computable selector.} On two zero rows a selector must commit to a bit after finitely many
queries. Put a single mark in the row it selected beyond all those queries. The same computation
now returns the forbidden bit.

\emph{One decision suffices.} Apply $\LimitedOmniscienceProblem$ to the first row using the projection
program. Its answer $0$ says that row is available. Its answer $1$ guarantees that the second row
is available. Return the answer unchanged.

\emph{Why the decision cannot be recovered.} Suppose $K,H$ reduce $\LimitedOmniscienceProblem$ to
$\LesserOmniscienceProblem$. At each valid input the query must be valid, since a solver may be
undefined elsewhere. Moreover, each legal bit can be returned by a solver using the constant name
for that bit at this query. Fix the all-zero input $z$. For each bit there are two possibilities.
If it is forbidden at $K(z)$, a mark witnesses this, and finite use for $K$ preserves that mark on
a prefix neighborhood of $z$. If it is legal, the first output of $H$ on $z$ paired with its constant
name is zero. Finite use preserves this computation wherever that bit remains legal near $z$.
Intersect the two neighborhoods and put a single late mark in $z$. Some bit is legal at the new query,
yet it still produces zero where the decision must be one.

\emph{Why one decision cannot choose a natural number.} The forward reduction is in
§{sec:weihrauch-lpo-choice}. Suppose $K,H$ give the reverse reduction. If $K(a)$ ever has a nonzero
entry on a valid input, that entry fixes the answer $1$ on a prefix neighborhood of $a$.
With the constant name for $1$, the first output of $H$ is then fixed at some $m$ after a further
finite prefix. Keep that prefix, append $m+1$ and fill the tail with the same value. Only finitely
many numbers have been excluded, so the input is valid, yet $m$ is forbidden.
Thus every valid input must give the answer $0$. Starting with the empty enumeration, repeat the
same argument with the constant name for $0$ to obtain the final contradiction.
\end{proof}

## Parallel Calls and Limits {#sec:weihrauch-limits}

\begin{mathmeta}
  \define{ParallelProblem,LimitProblem}
\end{mathmeta}

The \termdefine{countable parallelization} $\ParallelProblem{F}$ takes a sequence of valid instances
and returns a sequence containing one solution to each. All instances must be supplied before any
answers are read. Code row $k$ by $p_k(s)=p(\NatPair{k}{s})$. For parallel decisions store the
answer bits directly as $q(k)$. For the limit problem $\LimitProblem$, interpret the same array as
$x_s(k)=p_k(s)$. Each row must eventually be constant, and the output at $k$ is its eventual value.
No stage of stabilization is supplied.

\begin{theorem*}[Parallel decisions compute a limit]
$$\ClosedChoiceNaturals\WeihrauchReducesTo\LimitProblem
\WeihrauchEquivalent\ParallelProblem{\LimitedOmniscienceProblem}.$$
\end{theorem*}

\begin{proof}[Proof]
\emph{Choosing by revising a guess.} Start with $m_0=0$. At stage $s=\NatPair{t}{i}$, increase
$m_s$ by one if $a(i)=m_s+1$, and otherwise keep it. This revisits each entry arbitrarily late.
The guesses never exceed any allowed number, since no such number can be excluded.
They therefore stabilize. If the final guess were excluded, revisiting that exclusion would
increase it again. Put $x_s(k)=m_s$ for every $k$ and pass the limit name through unchanged.
The update uses one query, equality testing and addition in the recursion of §{sec:lambda-input-recursion}.

\emph{Approximating parallel answers.} Put $x_s(k)=0$ if $\sum_{i<s}p_k(i)=0$ and $x_s(k)=1$
otherwise. The same prefix sum with queries redirected to row $k$ computes this array.
Each coordinate changes at most once, and its limit is the required bit. There need be no
single stage at which all coordinates have settled.

\emph{Finding stable coordinates.} For each $\NatPair{k}{s}$ ask $\LimitedOmniscienceProblem$
whether some $t$ satisfies $x_s(k)\ne x_{s+t}(k)$. Two queries, addition and the numerical
equality test followed by a zero test produce the input bit at $t$. Once the parallel answer
arrives, search in increasing order for the first $s$ whose answer is zero. Such an $s$ exists
for each $k$. The search term of §{sec:lambda-input-search} reads the answer component at
$\NatPair{k}{s}$, and the projection onto the original input then gives $x_s(k)$ at that address.
This last query explains why the postprocessor retains the input.
\end{proof}

<!-- formalization: skip-begin (comparison with Baire classes and external limit classification) -->
In §{sec:baire-class-functions}, taking a pointwise limit of continuous functions gives a function
of Baire class at most one. Here the approximations come with a single program for all stages.
The distinction between one guess for a natural number and a separate guess for every coordinate
is strict. Brattka, Gherardi and Pauly [@BrattkaGherardiPauly2021] show that
$\ClosedChoiceNaturals\StrictWeihrauchReducesTo\LimitProblem$.
<!-- formalization: skip-end -->

## Paths, Maximizers and Zeros {#sec:weihrauch-paths}

\begin{mathmeta}
  \define{ClosedChoiceOn,WeakKonigProblem,MaximizerProblem,IntermediateValueProblem,ConnectedChoiceOn}
\end{mathmeta}

<!-- formalization: skip-begin (closed-choice survey following Brattka, Gherardi, Pauly and Kihara) -->
For a computable metric space $X$, write $\ClosedChoiceOn{X}$ for the problem of selecting a point
of a nonempty closed set given an enumeration of basic open sets covering exactly its complement.
Brattka, Gherardi and Pauly [@BrattkaGherardiPauly2021] identify the following degrees, using
the usual function-space representation for continuous functions. The proofs of the classifications
in this section and the next are in the cited literature.

In weak König's lemma $\WeakKonigProblem$, the input is an infinite binary tree given by its
characteristic function, and a solution is an infinite path. The classification is
$$\WeakKonigProblem\WeihrauchEquivalent\ClosedChoiceOn{\CantorSpace}
\WeihrauchEquivalent\ParallelProblem{\LesserOmniscienceProblem}.$$
The key to the parallel comparison is to ask one question for every finite binary sequence, before
knowing which nodes the path will visit. A child is ruled out as soon as some level of its subtree
is empty. Only the first such exclusion is recorded, breaking ties in favor of excluding the left
child. This precaution keeps the question legal even at a node where both subtrees die out.
At a node with arbitrarily long extensions, the answer always points to a child with arbitrarily
long extensions. In the other direction, the permitted sequences of answers form a closed subset
of Cantor space. A single forbidden answer already rules out a whole cylinder.

Consider a continuous real function $f$ on $\ClosedInterval{0}{1}$. We use the uniform supremum operation
from the cited classification. Given any name of the function, it computes a name of its supremum $M$.
For the computable case see §{sec:tte-computable-compactness}. The problem $\MaximizerProblem$ asks
for a point where $f$ attains $M$. In the closed-choice description of this problem, the open
condition $f(x)<M$ gives precisely the negative information about the maximizers.
The classification is
$$\MaximizerProblem\WeihrauchEquivalent\ClosedChoiceOn{\ClosedInterval{0}{1}}
\WeihrauchEquivalent\WeakKonigProblem.$$

For $\IntermediateValueProblem$ assume $f(0)<0<f(1)$ and ask for any zero. Write
$\ConnectedChoiceOn{X}$ for closed choice restricted to connected sets. The comparison is
$$\LesserOmniscienceProblem\WeihrauchReducesTo\IntermediateValueProblem
\WeihrauchEquivalent\ConnectedChoiceOn{\ClosedInterval{0}{1}}
\StrictWeihrauchReducesTo\WeakKonigProblem.$$
The equivalence concerns the problems. The zero set itself need not be connected.
The flat interval in §{sec:effective-topos-zero-selection} illustrates the lower bound.
At parameter zero either side is possible, while opposite signs of an arbitrarily small
perturbation force all zeros to opposite sides.

Choosing one binary expansion of one real in §{sec:tte-binary-signed-digit} is more restricted
than choosing an arbitrary path. At $1/2$ the two expansions start with different bits.
Kihara [@Kihara2025Realizability] describes the binary expansion problem using trees with at most
two nodes at each level. The equivalence with unrestricted $\WeakKonigProblem$ above concerns
the choice of a maximizer.
<!-- formalization: skip-end -->

## How the Space Affects Closed Choice {#sec:weihrauch-choice-spaces}

<!-- formalization: skip-begin (external classification by space and comparison with Borel measurability) -->
The comparisons in [@BrattkaGherardiPauly2021] do not form a linear order. Two points give
$\LesserOmniscienceProblem$. On the countable discrete space, $\ClosedChoiceNaturals$ allows
finitely many revisions with no prescribed bound. It is incomparable with
$\ClosedChoiceOn{\CantorSpace}$. On the unit interval, restricting the input to nonempty closed
intervals gives the intermediate value degree, while allowing arbitrary nonempty closed sets gives
the full Cantor-space degree.

For Baire space the same selection task goes beyond a single limit:
$$\LimitProblem\StrictWeihrauchReducesTo\ClosedChoiceOn{\BaireSpace}.$$
For single-valued maps between computable Polish spaces, reducibility to this last choice problem
characterizes effective Borel measurability [@BrattkaGherardiPauly2021]. The qualification
“single-valued” matters when comparing this result with tasks that admit many different witnesses.
<!-- formalization: skip-end -->

<!-- formalization: skip-begin (external Weihrauch classification of perfect-set problems) -->
The classical results in §{sec:perfect-set-theorem} and §{sec:cantor-bendixson} also give rise to uniform
computational problems. Cipriani--Marcone--Valenti [@CiprianiMarconeValenti2025] study their Weihrauch degrees,
distinguishing the task of finding a nonempty perfect subset of an uncountable closed set from computing its
\termuse{perfect kernel} or a Cantor--Bendixson decomposition with an enumeration of the
\termuse{scattered part}. The representations of the input and output are part of each problem's specification;
for some of these tasks, the degree also depends on the underlying Polish space. Their analysis reaches the
level of coanalytic comprehension and connects the existence theorems of the first part of this book with the
uniform computational comparisons developed here. The classifications and their proofs are left to the cited
paper.
<!-- formalization: skip-end -->

<!-- formalization: skip-begin (external connections between Weihrauch degrees and realizability) -->
Weihrauch degrees also help construct realizability interpretations. Kihara [@Kihara2025Realizability]
uses Lifschitz-like relative realizability to transfer selected separations between Weihrauch degrees to
separations between principles over intuitionistic Zermelo--Fraenkel set theory, without assuming countable
choice. A complementary connection is his game description of
\termforwardas{Lawvere--Tierney topology}{Lawvere--Tierney topologies} on the effective
topos [@Kihara2023]. That description extends generalized Weihrauch reducibility using imperfect information;
it does not identify the ordinary one-call Weihrauch degrees with the lattice of all such topologies.
§{sec:inside-effective-topos} returns to this connection from the perspective of internal logic.
<!-- formalization: skip-end -->
