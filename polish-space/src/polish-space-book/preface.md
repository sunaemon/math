# Preface {#sec:front-matter .unnumbered}

## Introduction {#sec:introduction}

\begin{mathmeta}
  \forward{BaireSpace,CantorSpace,NN,QQ,R,Fsigma,Gdelta,SetDifference,IncludedIn}
  \forward{PartialFunctionMap,PowerSet,OpenInterval,ClosedInterval,Abs,IndicatorFunction}
  \forward{Pairing,NamePair,NatPair,TreeBody,EquivalenceClass,MeasureClass}
  \vars{n}{Nat}
  \vars{q}{Rat}
  \vars{p}{Name}
\end{mathmeta}

When is a condition defining a set simple? On the real line, consider the rationals and the irrationals:
$$
\QQ = \bigcup_{q\in\QQ}\{q\}, \qquad
\SetDifference{\R}{\QQ} = \bigcap_{q\in\QQ}(\SetDifference{\R}{\{q\}}).
$$
Each singleton is closed, so the first expression displays the rationals as a countable union of closed sets,
an $\Fsigma$ set. Its complement is a countable intersection of open sets, a $\Gdelta$ set.

For a subset $A\IncludedIn\R$, consider its \termforward{indicator function} $\IndicatorFunction{A}$:
$$
\IndicatorFunction{A}(x)=\begin{cases}
1 & \CaseIf{x\in A}, \\
0 & \CaseIf{x\notin A}.
\end{cases}
$$
Can continuous real-valued functions approximate $\IndicatorFunction{A}$ pointwise? For a nonempty
closed set $F$, the answer is yes:
$$
f_{F,n}(x)=\max\{0,1-n d(x,F)\}\longrightarrow \IndicatorFunction{F}(x).
$$
The distance to $F$ is continuous. At a point of $F$ each approximant equals $1$; outside $F$, the positive
distance makes the approximants eventually $0$.

The indicator of the rationals behaves differently: no sequence of continuous real-valued functions
converges to it at every point. The obstruction comes from the complexity of preimages. For any
pointwise limit of continuous functions, the preimage of an open set is $\Fsigma$. But
$$
\IndicatorFunction{\QQ}^{-1}\bigl(\OpenInterval{-1/2}{1/2}\bigr)=\SetDifference{\R}{\QQ},
$$
and the irrationals are not $\Fsigma$, by the Baire category theorem. In the form needed here, the theorem
says that a countable intersection of dense open subsets of a complete metric space is dense. If the
irrationals were a countable union of closed sets, each of those sets would have empty interior. Their
complements, together with the complements of all rational singletons, would then be dense open sets with
empty intersection. Thus the complexity of a set can
rule out a proposed continuous approximation.

Two successive stages of pointwise limits do suffice. Enumerate the rationals and let $F_n$ consist of the
first $n+1$ of them. Each $\IndicatorFunction{F_n}$ is a pointwise limit of continuous functions by the closed-set
construction, and $\IndicatorFunction{F_n}$ in turn converges pointwise to $\IndicatorFunction{\QQ}$. Call
continuous functions Baire class zero. A function is of Baire class one if it is a pointwise limit of a
sequence of continuous functions, and of class two if it is a pointwise limit of a sequence of class-one
functions. Thus $\IndicatorFunction{\QQ}$ has class $2$ and cannot have class $1$.
§{sec:baire-class-functions} proves these claims and relates the Baire classes to the number of stages needed
to construct preimages from open sets. The distinction between one limit and two is a concrete consequence of
that complexity.

<!-- formalization: skip-begin (preface roadmap and background vocabulary) -->

Along the definability line, we turn set-building recipes into explicit data. Starting from open intervals with
rational endpoints, repeated complements and countable unions generate the \termforwardas{Borel set}{Borel sets}.
A \termforward{Borel code} records such a construction as a countable, well-founded tree: leaves specify basic
open sets, internal nodes specify complements or countable unions, and well-foundedness means that following
successive subcodes always terminates. For a Borel set in $\PowerSet{\R}$, such a code makes the set available
to algorithms, to statements quantifying over individual sequences of natural numbers,
and to reinterpretation inside other models of set theory. A model here consists of a domain and a membership
relation on it for which the axioms in question hold. Code complexity and set complexity must still be kept
distinct: the Borel hierarchy sorts sets by the stages at which they can be built from open and closed sets by
countable unions and intersections. The least level containing a set on either side of this hierarchy is its
Borel rank. Each code has an ordinal level that bounds the Borel rank of the set it defines. A leaf has
level one. Adding a double complement raises the level of the code without changing the set.

A Polish space is a separable topological space whose topology is induced by some complete metric. A subset of
such a space is analytic if it is the projection of a closed subset of its product with another Polish space,
and iterating projection and
complement produces the projective hierarchy. Two central themes build on this hierarchy. The first is
classification: equivalence relations on Polish spaces model classification problems and are compared by
\termforward{Borel reducibility}. On any topological space, the Borel sets form the smallest family containing
the open sets and closed under complements and countable unions. A map is Borel if the preimage of every open
set is Borel. One equivalence
relation is Borel reducible to another if a Borel map sends two points to equivalent points exactly when the
original points are equivalent. The second is set-theoretic sensitivity: \termforward{forcing} extends a model
of set theory, called the ground model, by adjoining new objects. A statement is absolute between two models
if it has the same truth value in both for the parameters in question. We use forcing to distinguish such
statements from regularity assertions that Zermelo–Fraenkel set theory with the axiom of choice (ZFC) leaves
undecided. Choice asserts that every family of nonempty sets admits a function choosing one element from each.
Effective descriptive set theory adds algorithmic restrictions on codes
and defining predicates, while its relativized form permits computations querying a fixed infinite sequence of
natural numbers as a parameter, without requiring that parameter itself to be computable. Effective
definitions without a free real parameter give the lightface hierarchy. Its boldface counterpart allows such a
parameter. Classical boldface classification dichotomies, including the Silver and
Harrington--Kechris--Louveau theorems, are proved here
through this lightface route. Effective ranks and topologies yield definable invariants independent of auxiliary
choices, and relativizing to the parameter coding a classical Borel relation recovers the boldface theorem.

<!-- formalization: skip-end -->

For example, consider the natural-number codes of programs that return a natural number on input 0.
Finite computations witnessing an output let us computably enumerate the members, although no program decides
membership in every case. In the discrete topology on the natural numbers, however, every subset is open and
closed, including this one. Its computational difficulty is therefore not a high level of the ordinary Borel
hierarchy. The effective hierarchy distinguishes the existence of a computable enumeration from computable
decidability. The same set thus makes visible the difference between topological and effective complexity.

<!-- formalization: skip-begin (preface introduction and forward references) -->

Just as Borel codes turn sets into countable data, the second line of the book, realizability, represents
individual points by countable approximation data. A real number $x$ can be described by choosing, for each
$n\in\NN$, a rational number $q_n$ with $\Abs{q_n-x}\le 2^{-n}$. Shifting the index by one step to
$r_n=q_{n+1}$ gives $\Abs{r_n-r_m}\le 2^{-n}$ for all $m\ge n$ by the triangle inequality, so the shifted
sequence satisfies the pairwise condition for a fast \termforward{Cauchy name} without mentioning the limit $x$
in advance. Data representing an object under a specified rule are called a
\termforwardas{represented-space name}{name} of that object. Many names represent the same point, so an object
and its names must be kept distinct.

Because programs are coded by natural numbers, only countably many reals admit a program computing rational
approximations within $2^{-n}$; noncomputable reals necessarily exist. A realizer of a map transforms any name
of an input into a name of its image. It is computable if a single program performs this transformation for
all valid input names. The substantive questions along the realizability line are which points, sets, and maps
admit computable realizers, and how that answer changes
when the representation is changed. When a program computes on a name supplied as input, it queries entries of
that name at chosen indices, and any terminating evaluation of one output coordinate inspects only finitely
many input coordinates. Later chapters use lambda terms as programs. A lambda term is a variable, an
application of one term to another, or an abstraction binding a variable in a term. In a beta-reduction, the
argument replaces the occurrences of the variable bound by this abstraction in its body. Bound variables are
renamed when necessary so that a free variable of the argument does not become bound. This is capture-free
substitution. Input queries supply the requested entries of a name.

Assigning natural-number codes to rationals lets us regard approximation sequences as points of
\termforward{Baire space} $\BaireSpace$, the space of infinite sequences of natural numbers. Its basic open
sets are \termforwardas{cylinder}{cylinders}, obtained by fixing a finite prefix, that is, the first finitely
many entries of a sequence. A
\termforward{representation} of a space $X$ is a partial map $\PartialFunctionMap{\delta}{\BaireSpace}{X}$
that supplies at least one name for every point: $\delta(p)=x$ means that $p$ names $x$. A space equipped with
such a representation is a represented space. Several names may have the same image. A transformation of names
is continuous when, at each input name, every finite output
segment is determined by some finite input segment. Continuity of such a transformation and continuity of a
map between the represented spaces are related only after the representations have been specified.

In set theory and descriptive set theory, subsets $A\IncludedIn\omega$ and infinite sequences $p\in\BaireSpace$
are themselves called *reals*. Each subset $A\IncludedIn\omega$ is identified with a point of Cantor space,
the space of infinite binary sequences with the product topology. This point is the binary sequence
$\IndicatorFunction{A}\in\CantorSpace$ recording whether $n\in A$ at each coordinate $n$. Coding pairs of
natural numbers by natural numbers also records a sequence $p\in\BaireSpace$ through its graph as a subset of
$\omega$.
When a later chapter encodes a Borel code as a real or relativizes to a real parameter, that real is the sequence
$p\in\BaireSpace$ recording the data itself; when $p$ is used instead as a name of a point on the real line $\R$,
that point is the represented value $\delta(p)$.

For a concrete example, restrict to $x\in\ClosedInterval{0}{1}$ and consider translating a Cauchy name into a
\termforward{binary expansion}, allowing either expansion when a point has two. For each desired number $n$ of
fractional digits, does some finite prefix $r_0,\ldots,r_m$ of the input name determine a valid output prefix?
The index $m$ is allowed to depend on both $n$ and the input name, so this is a continuity question on the
space of names rather than on the real interval alone.

Away from dyadic rationals, sufficiently accurate approximations settle the first $n$ binary digits.
Near $1/2$, however, there is no bound on the input index $m$ that works for all names even for the first digit.
This lack of a uniform bound is compatible with pointwise continuity away from the dyadic rationals.
At $1/2$ itself, consider the constant Cauchy name of $1/2$. Every finite prefix of this name extends both to a
name of a real strictly below $1/2$ and to a name of a real strictly above $1/2$. These two reals require
different first binary digits.
Consequently no translator can continuously select a binary expansion on all valid input names, even though
either expansion of $1/2$ is permitted. \termforwardas{signed-digit representation}{Signed-digit
representations} start at one half and successively add or subtract one quarter, one eighth, and so on, also
allowing a zero contribution at each step. The overlapping choices remove this boundary obstruction: one can compute
a Cauchy name from a signed-digit name and conversely. §{sec:cauchy-representation-admissibility} proves the
topological distinction, and §{sec:tte-binary-signed-digit} constructs the lambda programs. This single example
shows how changing a representation changes the operations that can be realized.

Selection from a defined relation connects the two lines. On $\R$, the relation $\Abs{x-k}\le 1/2$ permits an
integer $k$ within distance $1/2$ of $x$, leaving two choices at each half-integer; choosing the larger integer
at ties singles out a rounding function with jump discontinuities. More generally, let each input
$x\in X$ have a nonempty set of permitted outputs $A_x\IncludedIn Y$. This set is the section of the relation
at that input. A selector is a function satisfying
$f(x)\in A_x$ for every input. Uniformization replaces each nonempty section by a singleton contained in it. A
relation is Borel if it is a Borel subset of the product. A Borel selector is a selector that is a Borel map.
The rounding function above is one, but even a Borel relation need not admit one. Part II studies which
conditions on sections make Borel uniformization possible. On the realizability side, computing a
selector $f$ requires every name of the same $x$ to produce names of the same point $f(x)$,
whereas realizing the multivalued problem $x\mapsto A_x$ permits different names of $x$ to yield names of
different members of $A_x$. A problem is Weihrauch reducible to another if computable operations on names
suffice to prepare one call to the second problem and turn any valid answer, together with the original input,
into a solution of the first. Part IV develops this distinction through Weihrauch reducibility in
§{sec:weihrauch-reducibility} and zero-selection problems in §{sec:effective-topos-zero-selection-problems}.

Polish spaces provide a common setting because they contain rich analytic examples while admitting
approximation and coding by countable data. A \termforward{Polish space} is \termforward{separable} and
\termforward{completely metrizable}. Separability supplies a countable dense set, and a complete compatible
metric ensures that Cauchy approximations have limits in the space. These are existence assertions:
separability alone supplies neither a computable enumeration of the dense set nor an algorithm for its
distances or for approximating a given point. Those require additional effective structure.

The book has five parts. Part I, Polish Spaces and Borel Structure, develops the topological tools for moving
between spaces and their codes. It establishes the behavior of Polish, Baire, and Cantor spaces, then builds
the Borel hierarchy and the basic naming and refinement constructions. Its purpose is to make later changes of
presentation precise: which information is retained, which maps are continuous, and when the Borel sets remain
the same.

Part II, Definability and Classification, studies the consequences of definability for regularity, selection,
and classification. Projection leads from Borel sets to analytic sets, and separation and uniformization
provide tools for recovering information and choosing witnesses. Measures, games, and group actions supply
applications in which these tools reveal both regular behavior and obstructions to classification under Borel
reducibility. Results proved here are distinguished from deeper results cited from the literature.

Part III, Effective Definability and Forcing, studies how definability depends on the ambient universe and
on restrictions on definitions and parameters. Forcing constructs extensions of set-theoretic models and
examines preservation and independence. Effective descriptive set theory develops lightface hierarchies,
ranks, and refinement tools, culminating in proofs of the Silver and Harrington--Kechris--Louveau (HKL)
dichotomies used in Part II. These are two continuations of the definability line; the effective proofs do
not require the forcing chapter.

Part IV, Computation and Realizability, develops the realizability line through computations on names.
Type-2 Theory of Effectivity (TTE) supplies the realizer language for computable analysis, algorithmic randomness,
and Weihrauch reducibility. In Type-2 computation, a program queries entries of an infinite input name as needed.
Domain theory studies spaces of partial information, and the realizability chapters
interpret mathematical statements and maps through their realizers. This part can be entered from the naming
and representation tools of Part I, with additional prerequisites indicated along the reading paths below.

Part V, Outlook and Appendices, brings together the book's closing synthesis and technical foundations. The
outlook returns to the relation between definitions, names, and classification problems across modern research
programs. The appendices supply both foundational reference material and the internal-model and lambda-calculus
engines that support the main chapters along the reading paths below.

<!-- formalization: skip-end -->

## How This Book Differs {#sec:how-this-book-differs}

<!-- formalization: skip-begin (preface comparison with related books, not a proof obligation) -->

Several standard books explore parts of this terrain in greater depth. To see the distinction between a Polish
space and a standard Borel space, keep the points of a Polish space and its Borel sets but forget which sets
are open. A standard Borel space is a set with a specified family of subsets that is exactly the family of
Borel sets for some Polish topology on that set. Kechris
[@Kechris1995] remains the central reference for classical descriptive set theory on Polish and standard Borel spaces.
Moschovakis [@Moschovakis2009] develops the projective and effective hierarchies with a much fuller recursion-theoretic
apparatus. Gao [@Gao2009] is the natural reference for invariant descriptive set theory, especially Polish-group actions
and Borel reducibility. Kunen [@Kunen1980] and Jech [@Jech2003] give forcing and modern set theory at a level far beyond
what is needed here. Weihrauch [@Weihrauch2000] develops computable analysis through representations, while
van Oosten [@vanOosten2008] develops the categorical theory of realizability.

This book follows proofs across the boundaries between fields. Polish spaces
provide the common language. We describe a point by a Cauchy name, a closed set by a tree, and a computable
map by a procedure that translates names. The early chapters develop these descriptions in detail because
later proofs depend on exactly what information each description preserves.

The Silver and Harrington--Kechris--Louveau dichotomies first appear as tools for classifying equivalence
relations. To prove them, §{sec:effective-dst-dichotomies} fixes a parameter coding the relation, carries out
the lightface constructions relative to that parameter, and transfers the conclusions back to Polish spaces.
The parameter stays fixed throughout the proof and need not itself be computable.

The proof of measure absoluteness in the appendices turns on what a Borel code preserves.
A transitive model may contain only some of the points of a Borel set. Why, then, should it compute the
same measure? §{sec:appendix-borel-absoluteness} shows how to transfer coded inclusions even to new points.
§{sec:appendix-measure-absoluteness} constructs measure values inside the model and proves that the value
it assigns to a Borel code on Cantor space agrees with the external measure of the set defined by that code.
This is the comparison used to develop random forcing in §{sec:appendix-random-forcing}.

We use a single untyped lambda calculus with beta-reduction and input queries for every computational
construction. Its terms express numerical recursion, higher-order composition and currying, Type-2 computation
on infinite names, and the numerical index partial combinatory algebra of the effective topos.
Keeping the calculus fixed lets us isolate the effect of changing how a function is given to a program.

Consider the two zero-selection problems in §{sec:effective-topos-zero-selection-problems}. In TTE a program
queries a name of the function. Each output coordinate depends on only finitely many answers at the given
input, so the resulting map on names is continuous on its domain. We can keep those answers fixed while
varying the function enough to rule out the proposed approximation to a zero. In the effective topos the
selector receives a numerical index for a program that realizes the function. It can inspect the index
itself, so the finite-query argument no longer applies directly. We use self-reference to construct
a function whose zeros contradict the selector's own output.

The English and Japanese editions can each be read on their own. The arguments are written in ordinary
mathematical language and require no knowledge of Lean syntax. Readers who want to examine a proof more
closely can move in either direction in the formalization viewer, from a linked sentence, proposition, or
proof step in either language to the corresponding Lean 4 declaration and back. These links run through
the chapters and appendices, from the reductions of closed lambda terms to the comparison of internal
and external measures.

The 1,143 modules of the formalization accompanying this edition use no proof placeholders and introduce
no axioms of their own. §{sec:external-results} distinguishes results proved here from those we invoke
from the literature. When a cited theorem is taken as a hypothesis, Lean checks the deduction from that
hypothesis. Checking the proofs also changes what readers see on the page. When formalization reveals a
hidden parameter, a use of choice, or a missing step between a code and the object it denotes, we make
that dependence or step explicit in the written argument.

From classical set theory to the effective topos, Polish spaces give us a common setting in which to ask
three questions. Does each input admit a solution? Can we define a rule that selects one, and with what
parameters? Can one program take any name of any valid input and return a name for a solution?

<!-- formalization: skip-end -->

## Expected Reader {#sec:expected-reader}

<!-- formalization: skip-begin (preface reader prerequisites, not a proof obligation) -->

The common starting prerequisite across the book is **standard undergraduate metric and point-set topology**:
metric spaces, completeness, compactness, separability, continuous functions, homeomorphisms, and ordinary
comfort with the real numbers and $\varepsilon$--$\delta$ arguments. Baire category is developed from scratch
in §{sec:baire-category}. Readers entering the measure, random-forcing, or algorithmic-randomness chapters
also need **a first course in measure theory**: $\sigma$-algebras, measurable functions, finite measures,
Lebesgue integration and the standard convergence theorems, product measures, and basic independence. The
topological, game-theoretic, classification, Type-2 computability, domain-theoretic, and realizability routes
do not require measure theory until measure-specific chapters are chosen.

The later chapters are at graduate level. The appendices supply definitions and supporting constructions, but
the proofs of Silver's dichotomy and the HKL dichotomy, the internal forcing constructions, and the
realizability chapters require sustained work with several layers of coding. On a first reading, it is
reasonable to learn the statements and applications of these results before studying their proof constructions.
The reading paths in §{sec:reading-paths} indicate where to return.

No prior graduate course in real analysis, functional analysis, or category theory is required for the core
development. Polish-space-specific measure tools — regularity, spaces of probability measures, disintegration,
zero-one laws, and measure algebras — are developed or stated where they are used in §{sec:borel-measures}; in
particular, §{sec:disintegration} represents conditional expectations of indicator functions as compositions of
real-valued measurable functions on the base space with the projection. We cite existence of conditional expectations
and measurable factorization to construct the probability kernel. Specialist examples also draw on compact spectral
and operator-algebra facts and categorical metatheorems, all cataloged in
§{sec:external-results}.

## How to Use the Appendices {#sec:using-appendices}

Four appendices review the foundations of metric spaces, first-order logic, ZFC, and category theory. Readers
new to one of these subjects can use the corresponding appendix alongside an introductory textbook. The other
eight appendices give the constructions and proofs used in the main chapters.

*   §{sec:appendix-metric-spaces} — basic definitions of metrics and topology, zero-dimensionality equivalences,
    cover refinement, and metric paracompactness.
*   §{sec:appendix-logic} — first-order syntax, deduction, semantics, Gödel completeness, the first
    incompleteness theorem, and definitional extensions.
*   §{sec:appendix-set-theory} — ZFC axioms, ordinals, transfinite recursion, cardinality, the cumulative hierarchy,
    universe conventions, and the Lévy hierarchy.
*   §{sec:appendix-internal-models} — transitive models, internal constructions, ranks, recursion,
    and ordinal enumerations.
*   §{sec:appendix-forcing-background} — forcing notions, names, the forcing theorem, and generic extensions.
*   §{sec:appendix-borel-absoluteness} — internal Borel interpretations, rank certificates, and closed inclusions.
*   §{sec:appendix-measure-absoluteness} — internal approximations, real measure values, and measure absoluteness.
*   §{sec:appendix-random-forcing} — internal measure algebras, Borel truth, and random generic points.
*   §{sec:appendix-lambda-computability} — lambda calculus, numerical computation, program indices,
    and universal evaluation.
*   §{sec:appendix-type-two-computation} — input names, relative computation, and represented-space realizers.
*   §{sec:appendix-effective-computations} — programs for metric tests, trees, Turing jumps, ordinals, and
    Borel codes.
*   §{sec:appendix-category-realizability} — categories, toposes, partial combinatory algebras, assemblies,
    and the tripos-to-topos construction.

A reader can work through an appendix before the chapter that depends on it, or use the cross-references as a glossary
while reading.

<!-- formalization: skip-end -->

## Reading Paths {#sec:reading-paths}

<!-- formalization: skip-begin (preface reading guidance, not a proof obligation) -->

**Shared core.** Begin with Polish spaces in §{sec:polish-spaces}, cylinders and trees in
§{sec:cantor-baire-space}, the Borel hierarchy and Borel codes in §{sec:borel-structure}, and perfect sets and
standard Borel coding in §{sec:perfect-sets-standard-borel}. Before the Cantor–Baire Borel isomorphism,
read §{sec:infinite-subsets-omega} for the gap map on infinite subsets of $\omega$. Standard Borel coding
represents points, closed sets, or maps by elements of a standard Borel space. Continue through Cauchy names in
§{sec:cauchy-representation-admissibility} and Polish embeddings and Borel-preserving refinements in
§{sec:polish-embeddings-refinements} to analytic sets in §{sec:analytic-sets-suslin-schemes} and separation,
uniformization, and Lusin--Suslin in §{sec:separation-uniformization-lusin-souslin}. Then read
§{sec:standard-borel-classification-closed-sets} to see how Lusin--Suslin completes the classification of
uncountable standard Borel spaces up to Borel isomorphism. The concrete Cantor and Baire models in
§{sec:concrete-cantor-baire-models} and the Baire-class hierarchy in §{sec:baire-class-functions} can be
revisited when needed for their applications.

**Measures or games.** For probability, continue to §{sec:borel-measures}. Its opening guide lists the results
cited in the proof of disintegration. For games, start with §{sec:determinacy}. Two players take
turns making moves indefinitely, each knowing all earlier moves. Player I wins if the resulting play belongs
to a specified set, the payoff set, and Player II wins otherwise. A strategy specifies a legal move for each
history at which it is the player’s turn. It is winning if it guarantees victory against every legal response.
A game is determined if one player has a winning strategy. Borel determinacy says that this holds whenever the
payoff set is Borel. Then read §{sec:wadge} on Wadge reducibility. One set Wadge-reduces to another if it is
the preimage of the second under a continuous map. On a first reading you can defer the proof in
§{sec:martin-borel-det}. It uses a covering to pass to an auxiliary game in which the preimage of the payoff
set is both open and closed. We say that the covering unravels the payoff set. A winning strategy then
transfers back to the original game. Martin’s cited papers prove the closed-set covering lemma itself. Neither
route requires
the other in full: only the measure-regularity game in §{sec:covering-game} needs the indicated measure
background.

**Classification and its proofs.** Read §{sec:polish-groups} and §{sec:borel-reducibility}, using the zero-one
law in §{sec:zero-one-laws} for nonsmoothness. First use the Silver and HKL statements to understand their
classification consequences. For the proofs, continue through §{sec:effective-dst} and the boundedness,
separation, and uniform-code tools in §{sec:effective-dst-ranks} to §{sec:effective-dst-dichotomies}, then
return to the classical deductions. The numerical and input-query prerequisites are specified at the
effective-DST chapter entries; forcing extensions are not needed for this proof route.

**Names and computation.** From §{sec:cauchy-representation-admissibility}, especially the binary and
signed-digit examples, go directly to §{sec:computable-polish-tte}. Use §{sec:lambda-calculus},
§{sec:lambda-basic-data}, and §{sec:lambda-input-realizers} for the computation conventions. Read the
input/output guarantees first and consult reduction-certificate and program-construction proofs when verifying
implementations. Then choose §{sec:computable-analysis} for compactness, measures, and Fourier examples,
§{sec:computational-choice-randomness} after the cylinder-measure algorithms, or §{sec:weihrauch-reducibility} directly
from represented maps. The effective-DST rank and dichotomy chapters can be skipped on this route.

**Forcing.** After Baire category in §{sec:baire-category}, Borel codes in §{sec:borel-codes}, and measure
algebras in §{sec:measure-algebras-maharam}, read §{sec:forcing}. Use the names and truth statements in
§{sec:forcing-names-valuation} and §{sec:forcing-relation} first. To check the internal constructions, return
through §{sec:appendix-logic}, §{sec:appendix-set-theory}, and §{sec:appendix-internal-models}, then follow
§{sec:appendix-borel-absoluteness}, §{sec:appendix-measure-absoluteness}, and §{sec:appendix-random-forcing}
in order. §{sec:forcing} identifies which examples require each layer.

**Domains and realizability.** A representation is admissible if it is continuous and names in any other
continuous representation of the same space can be translated continuously into names in this one, preserving
the point named. After studying admissible representations and the TTE foundations, proceed to
§{sec:domain-theory-quasi-polish}. Use §{sec:cat-basics} and §{sec:cat-equivalences} for the representation
comparison. For §{sec:effective-topos} and §{sec:inside-effective-topos}, add finite limits, exponentials,
internal logic, PCAs, and assemblies from the indicated sections of §{sec:appendix-category-realizability}. At
the opening of §{sec:effective-topos}, consult §{sec:forcing-names-valuation} and §{sec:forcing-relation}
first if reading the forcing comparison in §{sec:forcing-realizability-predicate-semantics}, or proceed
directly to §{sec:effective-topos-construction} for numerical realizability. The tripos-to-topos metatheorem
can be used as a stated result. Numerical indices, rather than arbitrary external names, are essential for the
effective-topos interpretation.

The following diagram records chapter references. A reference may supply a proof prerequisite, an application,
or a comparison; the routes above and the chapter entry guides distinguish those roles. The diagram is not a
requirement to read every earlier chapter.

\begin{center}
\DependencyGraph
\end{center}

<!-- formalization: skip-end -->

## Proof Conventions {#sec:proof-conventions}

<!-- formalization: skip-begin (preface proof conventions, not a proof obligation) -->

The book distinguishes results proved here from results whose proofs are left to the literature. We use the
following conventions throughout:

*   **Proof.** The argument derives the stated conclusion from its hypotheses, earlier results, the background
    specified in §{sec:expected-reader}, and explicitly cited external theorems. The main construction and essential
    implications are given in the text. Routine verifications may be compressed, but an essential case, a new lemma,
    or an additional hypothesis must not be hidden in an omitted step.
*   **Reference and discussion.** The proof is left to the cited literature. The passage identifies the result being
    used and explains its role and, where useful, the ideas behind its proof. Such an explanation does not claim to
    provide the proof itself.

The external results used or stated in the book are listed in §{sec:external-results}, independently of the
heading under which they appear.

Using an external theorem does not make a proof incomplete. The text states the form of the theorem needed,
identifies its source, and checks its hypotheses in the application. A heading such as **Proof from cited results**
emphasizes this dependence; it has the same standard of completeness as **Proof**. Any additional set-theoretic
assumption is stated explicitly. The heading describes the argument presented in that passage, not whether all of
its ingredients are proved in this book.

For constructions, the text specifies the parameters and choices on which the result depends. Existence of an
object is distinct from a procedure for selecting one. A claim of uniformity requires a single construction that
works for all the stated inputs, and a claim of computability requires the lambda terms and beta/query derivations
used to justify it.

The Lean development checks the statements and proof steps linked to it. A formal proof does not replace the
explanation in the text, and importing a checked external theorem does not mean that its proof has been reproduced
here. The connection between an imported theorem and the book's definitions must also be justified.

When the text derives a consequence from an external theorem whose proof is not available in Lean, the formalization
takes the required external statement as an explicit hypothesis and verifies the derivation from it. The statement
retains the hypotheses needed for the application. This checks the local implication, not the external theorem
itself; the dependency remains visible in the resulting Lean theorem.

### External Results {#sec:external-results}

The following inventory separates inputs to arguments given here from results stated without proof. Each reference
points to the passage that specifies the result and its source. The foundational prerequisites in
§{sec:expected-reader} are not listed theorem by theorem; specialist background and research surveys are
identified separately below.

**Inputs to proofs and constructions.**

*   The classical theorem that the set of ill-founded trees is not Borel, used in §{sec:analytic-sets} and
    §{sec:analytic-nonborel-transfer}. Part II uses this cited theorem to construct analytic non-Borel subsets of
    arbitrary uncountable Polish spaces before §{sec:edst-boundedness} proves coanalytic completeness and boundedness
    on tree codes.

*   Lusin--Novikov countable-section decomposition in §{sec:uniformization}. We derive the partial Borel maps from
    the decomposition and Lusin--Suslin.

*   Coanalytic scales, their closure property, and norm comparisons in §{sec:scales-pi11-uniformization}. We use
    these to construct the selector in Kondo uniformization.

*   Compactness and the Hausdorff--Vietoris topology of the closed-set hyperspace of a compact metric space in
    §{sec:effros-borel}. The points of this hyperspace are the closed subsets of the original space. These
    results supply the compact ambient hyperspace in the Effros--Borel argument.

*   Prokhorov--Varadarajan, completeness of the Lévy--Prokhorov metric, and Portmanteau in
    §{sec:prob-measure-space}. Weak convergence of probability measures means convergence of the integrals of
    every bounded continuous real-valued function to its integral against the limiting measure. We use these
    results in §{sec:prokhorov}.

*   Conditional expectation and its measurable factorization in §{sec:disintegration}. We construct and verify the
    probability kernel from these scalar inputs.

*   Martin's Borel determinacy and the closed-set covering construction in §{sec:martin-borel-det}. Lean imports
    Manthe's checked proof; the book proves how coverings that unravel Borel payoff sets yield determinacy and
    how to transfer strategies to the game convention used here.

*   Harrington's covering-game lemma excluding a winning strategy for Player I in §{sec:covering-game}. The
    coding, covering estimate, and deduction of measurability are proved here.

*   The Becker--Kechris Polish basis construction in §{sec:polish-group-continuization}. It supplies a Polish
    topology with the original Borel sets; we prove continuity of the action for that topology.

*   The Polish quotient theorem for closed subgroups in §{sec:polish-group-orbit-er}. The fact that this quotient is
    Polish is an input to the individual-orbit and Effros arguments.

*   The \termforward{Friedman--Stanley theorem} in §{sec:countable-graphs-case-study}. Composition with its graph
    coding gives universality for classification by countable structures.

*   \termforwardas{Hjorth theorem}{Hjorth's turbulence theorem} in §{sec:polish-groups-turbulence}, together with
    the closed-subgroup logic-action coding of §{sec:logic-actions}. We derive the incompatibility of turbulence
    with that classification.

*   The cylinder-density theorem in §{sec:random-forcing-detail}. We use its almost-everywhere conclusion to show
    that the density-exception set is null and hence avoided by the random generic point.

*   The Kondo--Addison basis theorem and agreement of relative constructible hierarchies in
    §{sec:forcing-absoluteness}. Shoenfield absoluteness is derived from these inputs and the locally proved tree
    absoluteness.

*   The projectively definable well-order in the constructible universe in §{sec:forcing-independence-regularity}.
    A well-order is a strict linear order in which every nonempty subset has a least element. Choosing the
    least real in each class of reals differing by a rational gives a Vitali set.

*   Density of compactly supported continuous functions in $L^1$ in §{sec:tte-fourier-norm-names}. This supplies
    existence of interval-step names; their transformations are constructed locally.

*   Diaconescu's theorem in §{sec:effective-topos-internal-logic}. The law of excluded middle asserts that for
    every proposition, it or its negation holds. Here the axiom of choice implies this law, so failure of
    excluded middle rules out full choice.

*   Numeralwise representability, arithmetic facts about each fixed numeral, and effective proof-certificate coding in
    §{sec:first-incompleteness}. The Rosser separation argument is proved from these arithmetization inputs.

**Results stated without their proofs.** The following statements and comparisons are also external. They must not
be counted as proved here merely because a nearby construction or a special case is formalized.

*   The \termforward{Lebesgue--Hausdorff theorem}, converse direction, in §{sec:baire-class-functions}; strictness
    of the Borel hierarchy at infinite countable levels on uncountable Polish spaces in §{sec:borel-hierarchy},
    complementing the finite-level strictness proved in §{sec:finite-borel-universal}; completeness of the set of
    valid Borel codes in §{sec:borel-codes-pi11}; and strictness of the projective hierarchy in
    §{sec:projective-hierarchy}.

*   The Fell-topology comparison and Kuratowski--Ryll-Nardzewski selection theorem in §{sec:effros-borel}, and the
    general Kuratowski--Ulam theorem in §{sec:zero-one-laws}; the topological zero-one law in §{sec:zero-one-laws}
    uses the rectangular comeagerness lemma proved there rather than the general theorem.

*   The analytic perfect-set and regularity results recorded in §{sec:regularity-independence}; Friedman's
    Zermelo-set-theory lower bound on the axioms required for Borel determinacy in §{sec:martin-borel-det}; the
    Martin--Harrington sharp characterization in §{sec:analytic-projective-det}; and the Martin--Steel--Woodin and
    Martin--Steel theorems in §{sec:axiom-of-determinacy} and §{sec:martin-steel-pd}.

*   Strictness of the difference hierarchy in §{sec:hausdorff-difference-hierarchy}, and the Steel--Van Wesep
    structure theorem and exact ordinal length of the coarse Borel Wadge hierarchy in §{sec:wadge-borel-hierarchy}.
    Wadge semi-linearity and Martin--Monk well-foundedness are proved here.

*   Birkhoff--Kakutani in §{sec:polish-groups-defn}; the \termforward{Feldman--Moore theorem}, universality of the
    free-group shift, and the Dougherty--Jackson--Kechris hyperfiniteness results in
    §{sec:countable-borel-er-hyperfinite}.

*   The Solovay model and projective-regularity consistency results, and Shelah's lower consistency bound, in
    §{sec:regularity-independence} and §{sec:forcing-independence-regularity}.

*   Kleene's tree theorem in §{sec:lightface-boldface}; completeness of Kleene's ordinal-notation set and Spector's
    uniqueness theorem showing that any two notations for the same recursive ordinal yield Turing-equivalent iterated
    jumps in §{sec:edst-ordinal-notations}; and Spector--Gandy in §{sec:edst-spector-gandy}.

*   The valuation--integral characterization of computable probability measures and the strict distinctions
    between the randomness notions in §{sec:tte-algorithmic-randomness}; computability of the unitary $L^2$
    Fourier transform and inverse in §{sec:tte-representation-strength}.

*   The de Brecht characterizations, closure results, and generalized hierarchy theorems in
    §{sec:quasi-polish-spaces}, and the Schröder--de Brecht admissible representation theorem in
    §{sec:domains-tte-equivalence}.

*   The general Hyland--Johnstone--Pitts tripos-to-topos theorem in §{sec:realizability-tripos} and the
    localic-topos identification in §{sec:localic-tripos-forcing-extensions}. The concrete effective-topos
    category, finite limits, exponentials, and classifier are constructed here.

*   The standard realizability validations of Church's Thesis, Markov's Principle, and the Continuity Principle in
    §{sec:effective-topos-internal-logic}, including the Kreisel--Lacombe--Shoenfield/Ceitin theorem. These are
    distinct from the finite-use theorem for TTE realizers proved here.

**Specialist background and surveys.** The examples also use Anderson and Anderson--Kadec homeomorphism theorems
in §{sec:sequence-spaces}, local-field facts in §{sec:polish-groups-defn}, and spectral and operator-algebra
results in §{sec:borel-reducibility} and §{sec:banach-spaces-case-study}. General categorical facts, including
Yoneda and the standard theory of adjunctions and topos logic, are recalled in
§{sec:appendix-category-realizability}. These backgrounds are not additional local proofs.

The classification landmarks in §{sec:above-e0}, the Vaught-conjecture and Ding--Zheng discussions in
§{sec:polish-groups}, the large-cardinal and forcing developments in §{sec:martin-steel-pd} and
§{sec:forcing-absoluteness}, the true-stage applications in §{sec:edst-true-stages}, and the Weihrauch-degree and
realizability-subtopos research in §{sec:weihrauch-paths}, §{sec:weihrauch-choice-spaces}, and
§{sec:effective-topos-index-zero-selection} are cited surveys. Their cited classifications and model constructions are
not used as unmentioned steps in the local proofs.

The formalization boundary is distinct from this expository boundary. In the companion Lean code, an external
ingredient may appear as an explicit hypothesis of a formalized implication, as a theorem imported from a library,
or only in the cited prose. Determining what is proved in this book therefore follows the mathematical statements
and citations listed here rather than the list of global axioms in Lean.

<!-- formalization: skip-end -->

## Terminology and Notation {#sec:terminology}

\begin{mathmeta}
  \vars{n}{Nat}
  \vars{x}{Real}
\end{mathmeta}

<!-- formalization: skip-begin (preface notation conventions, not a proof obligation) -->

This section records only global conventions used throughout the text. Topic-specific notation is introduced where it
first becomes active.

*   **Canonical.** This emphasizes independence from arbitrary auxiliary choices, relative to the specified objects
    and structure. When this independence holds only up to isomorphism, we specify the intended identification.
*   **Standard.** This indicates an established convention or a designated reference construction. The word alone
    does not assert uniqueness or independence of choices.
*   **Natural.** In mathematical usage, this emphasizes compatibility with the relevant maps. When naturality is
    meant in the categorical sense, we specify the maps and the commutativity condition. Ordinary uses, such as
    *natural entry point* for a suitable place to begin, are also allowed.

These are distinctions of emphasis, and a construction can be both canonical and natural. Established technical
terms, such as standard Borel space, retain their specific definitions.

\begin{mathmeta}
  \define{NN,ZZ,QQ,R}
\end{mathmeta}

*   **Number sets ($\NN$, $\ZZ$, $\QQ$, $\R$).** We write $\NN$, $\ZZ$, $\QQ$, and $\R$ for the sets of natural
    numbers, integers, rational numbers, and real numbers, taking $\NN = \{0, 1, 2, \ldots\}$ with $0$ included.

*   **Ordinals.** We use the von Neumann convention throughout, so each ordinal is the set of strictly smaller ordinals:
    $\alpha = \{\beta : \beta < \alpha\}$. In particular, $0 = \emptyset$, $1 = \{0\}$, $2 = \{0, 1\}$, and $\omega =
    \NN$. Although $\omega$ and $\NN$ are literally the same set, we usually write $\NN$ when arithmetic is in play and
    $\omega$ when ordinal structure or tree indexing is in play. For background, see
    §{sec:ordinals-von-neumann}--§{sec:ordinals-cofinality}.

*   **Countability.** A set is \termdefine{countable} if it admits an injection into $\omega$. This includes finite sets
    and the empty set. An infinite countable set is called \termdefine{countably infinite}.

*   **Spaces and separation axioms.** Topological spaces may be empty. Separation axioms such as the Hausdorff
    property are assumed only when stated or implied by other hypotheses. In particular, Polish spaces are Hausdorff
    because they are metrizable.

*   **Neighborhoods.** A neighborhood of a point is a set containing an open set that contains that point. A
    neighborhood need not itself be open; when this is required, we say "open neighborhood."

*   **Compactness.** Compact means that every open cover has a finite subcover. The word itself does not include
    a Hausdorff assumption. A compact subset is compact with its subspace topology.

*   **Subspaces and products.** Unless another topology is specified, subsets of topological spaces carry the
    subspace topology, and products carry the product topology.

*   **Monotonicity.** Increasing and decreasing allow equality. We use "strictly increasing" and "strictly
    decreasing" when strict inequalities are required.

\begin{mathmeta}
  \define{IncludedIn,StrictlyIncludedIn,PowerSet}
\end{mathmeta}

*   **Subset ($A \IncludedIn B$).** We use $A \IncludedIn B$ for inclusion, which allows equality, and $A
    \StrictlyIncludedIn B$ for strict inclusion. We do not use $\subset$.
\begin{mathmeta}
  \define{SetDifference}
\end{mathmeta}

*   **Power set ($\PowerSet{A}$).** We write $\PowerSet{A}$ for the set of all subsets of $A$.
*   **Set difference ($\SetDifference{A}{B}$).** We write $\SetDifference{A}{B}$ for the elements of $A$ that are not in
    $B$; in particular, $\SetDifference{A}{\{x\}}$ removes the point $x$ from $A$.
\begin{mathmeta}
  \define{disjointUnion,ExternalDisjointUnion,internalDisjointUnion,InternalDisjointUnion}
\end{mathmeta}

*   **External disjoint union ($A \disjointUnion B$).** We write $A \disjointUnion B$ when the two summands are treated
    as tagged, disjoint copies even if the underlying sets overlap.
    For indexed external sums, we write $\ExternalDisjointUnion_{i\in I} A_i$.
*   **Internal disjoint union ($A \internalDisjointUnion B$ and $\InternalDisjointUnion_{i\in I} A_i$).** We use the
    $\uplus$ notation for an ordinary union to indicate explicitly that the constituent sets are pairwise disjoint. No
    tags
    are added.
\begin{mathmeta}
  \define{Pair,Tuple,OpenInterval,SingletonSeq,ClosedInterval,LeftClosedInterval,RightClosedInterval}
\end{mathmeta}

*   **Pairs, tuples, and intervals ($\Pair{a}{b}$, $\Tuple{a,b,c}$, $\OpenInterval{a}{b}$, $\ClosedInterval{a}{b}$).**
    Ordered pairs and tuples are written with angle brackets. $\Pair{a}{b}$ is the pair of two objects: a point of a
    product, the coordinates of a point, or a structure such as $\Pair{X}{\tau}$, a set equipped with a topology;
    tuples of three or more components, such as the language $\Tuple{\mathrm{Rel}_L,\mathrm{Fun}_L,\mathrm{ar}_L}$,
    are written $\Tuple{a,b,c}$ in the same way. Set-theoretically, $\Pair{a}{b}$ is the Kuratowski pair
    $\{\{a\}, \{a, b\}\}$ of §{sec:zfc-axioms}, and angle brackets are used for pairs across both set-theoretic and
    typed contexts. Two-endpoint comma notation in parentheses denotes the open interval
    $\OpenInterval{a}{b} = \{x \in \R : a < x < b\}$ rather than an ordered pair, while ordinary parentheses still
    group expressions and function arguments. Three further operations also print with angle brackets: the pairing of
    morphisms $\Pairing{f}{g} : C \to A \times B$ into a categorical product, the pairing of names
    $\NamePair{p}{q} \in \BaireSpace$, and the recursive pairing of numbers $\NatPair{m}{n} \in \NN$. Their inputs
    can share the same sorts, so context distinguishes them through the sort of value required as well as the sorts
    of the entries: in the application-code map $\Pair{a}{b} \mapsto 3\NatPair{a}{b}+1$ of §{sec:lambda-syntax-codes},
    the left-hand side is an ordered pair in $\NN\times\NN$ and the right-hand $\NatPair{a}{b}$ is its natural-number
    code. The one-term sequence is written $\SingletonSeq{a}$. Closed and half-open intervals are written
    $\ClosedInterval{a}{b}$, $\LeftClosedInterval{a}{b}$, and $\RightClosedInterval{a}{b}$; later chapters also use
    square brackets in explicit notations such as the body $\TreeBody{T}$ of a tree and equivalence or measure
    classes $\EquivalenceClass{E}{x}$ and $\MeasureClass{\mu}{B}$.
\begin{mathmeta}
  \define{Length,Abs,Card,UnderlyingSet}
\end{mathmeta}

*   **Lengths, absolute values, cardinalities, and underlying sets ($\Length{s}$, $\Abs{x}$, $\Card{X}$,
    $\UnderlyingSet{X}$).** Vertical bars carry four different operators, told apart by the sort of the
    argument: $\Length{s}$ is the length of a finite sequence, $\Abs{x}$ is the absolute value or modulus
    of a real or complex number, $\Card{X}$ is the cardinality of a set, and $\UnderlyingSet{X}$ is the
    underlying set of a structured object. For a metric space this is the set of points with the metric
    forgotten. For an assembly in the later chapters on realizability, it is the set left after forgetting the
    assignment of realizers.
\begin{mathmeta}
  \define{Floor}
\end{mathmeta}

*   **Floor ($\Floor{x}$).** For $x \in \R$, $\Floor{x}$ denotes the greatest integer less than or equal to $x$.
\begin{mathmeta}
  \define{RestrictedSet}
\end{mathmeta}

*   **Restriction subscripts.** We use subscript conditions to restrict an ambient set:
    $\RestrictedSet{\NN}{\ge 1} = \{n \in \NN : n \ge 1\}$, $\RestrictedSet{\R}{>0} = \{x \in \R : x > 0\}$, and so on.
    More generally, if $R$ is a relation on $P$ and $t\in P$, then
    $$\RestrictedSet{P}{R t}:=\{s\in P:s\,R\,t\}.$$
    For an ordered set $\Pair{P}{\le}$, this gives the lower and upper sections
    $$\RestrictedSet{P}{\le t}=\{s\in P:s\le t\},
    \qquad
    \RestrictedSet{P}{\ge t}=\{s\in P:s\ge t\}.$$
\begin{mathmeta}
  \define{Ball,MetricBall,AmbientBall,Closure,AmbientClosure}
\end{mathmeta}

*   **Metric balls ($\Ball{x}{r}$, $\MetricBall{d}{x}{r}$, $\AmbientBall{X}{x}{r}$).** For a metric space $\Pair{X}{d}$,
    write
    $$\Ball{x}{r}:=\{y\in X:d(x,y)<r\}$$
    for the open ball with center $x$ and radius $r>0$.
    When the metric must be shown, write $\MetricBall{d}{x}{r}$; when the ambient space must be shown, write
    $\AmbientBall{X}{x}{r}$. Whether the subscript names a metric or an ambient space is determined by that symbol's
    role.
*   **Closures ($\Closure{A}$).** For a subset $A$ of a topological space, write
    $\Closure{A}$ for its closure. When the ambient space must be shown,
    write $\AmbientClosure{X}{A}$ for the closure of $A$ inside $X$.
\begin{mathmeta}
  \define{Diameter,MetricDiameter}
\end{mathmeta}

*   **Diameters ($\Diameter{A}$, $\MetricDiameter{d}{A}$).** For a bounded subset $A$ of a metric space with the ambient
    metric fixed by context, $\Diameter{A}$ denotes its diameter. The empty set has diameter $0$. For a nonempty bounded
    set, when the metric must be shown explicitly, write
    $$\MetricDiameter{d}{A}:=\sup\{d(x,y):x,y\in A\}.$$
    We describe an unbounded set as having infinite diameter rather than assign it a real-valued supremum.
\begin{mathmeta}
  \define{Sequence,IndexedFamily}
\end{mathmeta}

*   **Sequences and indexed families.** A sequence in $X$ is a function $x:\omega\to X$.
    We write $\Sequence{x_n}{n\in\omega}$ for this function,
    where $x_n=x(n)$ is its $n$th term. The subscript specifies the index range; for example,
    $\Sequence{x_n}{n\ge1}$ starts at $1$. We write $\IndexedFamily{U_i}{i\in I}$ for a family with index set $I$.
    When this notation is used as a set, it means the range $\{U_i:i\in I\}$, so repeated members occur only once.
\begin{mathmeta}
  \define{DomainOf,PartialFunctionMap,RelationComposition,InjectionMap,SurjectionMap}
\end{mathmeta}

*   **Domain ($\DomainOf{f}$).** For a function or partial function $f$, $\DomainOf{f}$ denotes its domain of
    definition. For a function $f:X\to Y$, the codomain is $Y$, and the range is the image $f(X)$.
    The range equals the codomain exactly when $f$ is surjective.
*   **Partial functions ($\PartialFunctionMap{f}{X}{Y}$).** This means that $f$ is a single-valued partial function
    whose domain is some subset of $X$. We use this notation instead of the harpoon notation common in computability
    texts.
*   **Composition ($\RelationComposition{S}{R}$).** For relations $R \IncludedIn X\times Y$ and $S \IncludedIn Y\times
    Z$, write
    $$\RelationComposition{S}{R}:=\{\Pair{x}{z}:\exists y\in Y\ (\Pair{x}{y}\in R\text{ and }\Pair{y}{z}\in S)\}.$$
    Function composition is the special case where $R$ and $S$ are graphs of functions; thus for $f:X\to Y$ and $g:Y\to
    Z$, $\RelationComposition{g}{f}$ sends $x$ to $g(f(x))$.
*   **Injections ($\InjectionMap{f}{X}{Y}$).** This means that $f$ is one-to-one as a map into $Y$.
*   **Surjections ($\SurjectionMap{f}{X}{Y}$).** This means that $f$ is onto $Y$.
\begin{mathmeta}
  \define{funcspace,seqPower}
\end{mathmeta}

*   **Function powers ($\funcspace{B}{A}$).** The notation $\funcspace{B}{A}$ means the set of all functions $B \to A$;
    the exponent is the domain and the base is the codomain. When $B$ is an ordinal $\beta$, we read a function in
    $\funcspace{B}{A}$ as a $\beta$-indexed sequence. Thus $\seqPower{A}{n}$ denotes the set of sequences of
    length $n$ with entries in $A$, for $n < \omega$, while $\seqPower{A}{\omega}$ is the space of infinite sequences
    with alphabet $A$. This notation collides with ordinal exponentiation when both $A$ and $B$ are ordinals. In the
    main text, $\omega^\omega$ denotes Baire space, the set of functions $\omega \to \omega$; §{sec:ordinals-arithmetic}
    explicitly marks the different ordinal-arithmetic reading.
<!-- Author note: Readers do not see the source-level macro call, only the rendered notation A^B. \funcspace{B}{A}
renders as A^B. First arg is the domain (= the exponent in the rendered output); second arg is the codomain (= the
base). The macro intentionally takes the domain first so that the macro-argument order matches the visual position of
the exponent in A^B. -->
\begin{mathmeta}
  \define{restrict}
\end{mathmeta}

*   **Restriction ($\restrict{f}{A}$).** For a function $f : X \to Y$ and a subset $A \IncludedIn X$, $\restrict{f}{A} :
    A \to Y$ denotes the restriction of $f$ to $A$.

<!-- Lean notation correspondence for the global notation above.

| Book notation | Lean notation |
| --- | --- |
| $A \IncludedIn B$ | `Set.Subset A B` |
| $A \StrictlyIncludedIn B$ | proper subset order on sets |
| $\PowerSet{A}$ | `Set alpha` for a type carrier; `Set.powerset A` or `{s : Set alpha // s ⊆ A}` on `Set alpha`;
`ZFSet.powerset A` in ZFC models |
| $\SetDifference{A}{B}$ | `Set.diff A B` |
| $A \disjointUnion B$ | `Sum alpha beta` |
| $\ExternalDisjointUnion_{i\in I} A_i$ | indexed `Sigma`/topological sum |
| $A \internalDisjointUnion B$ | `Set.union A B` plus disjointness |
| $\InternalDisjointUnion_{i\in I} A_i$ | `Set.iUnion A` plus disjointness |
| $\NN$, $\ZZ$, $\QQ$, $\R$ | `Nat`, `Int`, `Rat`, `Real` |
| $\RestrictedSet{P}{\le t}$ and variants | `setOf`, `Set.Iic`, `Set.Ici`, `Set.Iio`, `Set.Ioi` |
| $\Ball{x}{r}$, $\MetricBall{d}{x}{r}$, $\AmbientBall{X}{x}{r}$ | `Metric.ball x r` |
| $\Closure{A}$ | `closure A` |
| $\Diameter{A}$ | `Metric.diam A` for bounded sets; `Metric.ediam A` for the extended diameter |
| ordinals | `Ordinal` |
| $\PartialFunctionMap{f}{X}{Y}$ | usually a domain predicate/subtype; `Part` when partiality is the object |
| $\RelationComposition{S}{R}$ | `Relation.Comp R S` |
| function composition | `Function.comp g f` |
| $\InjectionMap{f}{X}{Y}$ | `Function.Injective f` |
| $\SurjectionMap{f}{X}{Y}$ | `Function.Surjective f` |
| $\funcspace{B}{A}$ | function type `B -> A` |
| $\seqPower{A}{n}$ | function type `Fin n -> A` |
| $\restrict{f}{A}$ | `Set.restrict A f` |
-->

<!-- formalization: skip-end -->

\part{Polish Spaces and Borel Structure}\label{part-topological-core}
