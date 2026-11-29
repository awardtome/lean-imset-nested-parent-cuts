# Nested-parent-set edges in universal-vertex cones

Let \(H=G-v\), where \(v\) is adjacent to every other vertex in the
finite skeleton \(G\). Write \(a_D(S)=c_D(S)\) and
\(b_D(S)=c_D(S\cup\{v\})\) for nonempty base sets \(S\subseteq V(H)\).
Say \(P\subsetneq Q\subseteq V(H)\) is **anchored** if every vertex
\(i\) of \(H\) has a distinct nonneighbor in \(P\).
Write
\[
\mathcal C=\{S\ne\varnothing:S\subseteq Q,\ S\nsubseteq P\}.
\]

**Theorem.** The convex hull of imsets admitting exact parent set
\(P\) or exact parent set \(Q\) at \(v\) is a face of
\(\operatorname{CIM}_G\). The exact-\(P\) layer alone is also a face.
If \(x\) is in the \(P\) layer and \(y\) is in the \(Q\) layer and
their lower imsets agree outside \(\mathcal C\), then \([x,y]\)
is a nondegenerate edge of the actual polytope.

**Consequence.** For a common anchored parent set \(P\) strictly
smaller than \(V(H)\), any two imset vertices agreeing on their
lower coordinates within \(P\) are at distance at most two. If
they are distinct and form a nonedge in the exact-\(P\) face,
their ambient distance is exactly two.

## 1. Isolating the parent layers

For every \(i\) choose a distinct nonneighbor \(r_i\in P\).
The upper pair coordinate \(h_i=b_D(\{i,r_i\})\) records the
unshielded collider \(i\to v\leftarrow r_i\). Fix \(h_i=1\) for
\(i\in P\) and \(h_i=0\) for \(i\notin Q\). These are binary
extreme coordinate restrictions. In their common face all of
\(P\) are parents of \(v\); consequently each \(h_i\) records
whether \(i\) is a parent, with none outside \(Q\).
The Lean version takes all eligible anchors, avoiding a choice map.

Since every \(i\in Q\) has a nonneighbor in \(P\subseteq Q\),
no member of \(Q\) can witness \(a_D(Q)=1\), so \(a_D(Q)=0\).
The universal-neighborhood identity
\[
b_D(S)=1\quad\Longleftrightarrow\quad a_D(S)=1\ \text{or}\
S\subseteq\operatorname{Pa}_D(v)
\]
then gives \(t=b_D(Q)=1\) precisely when all of \(Q\) are parents.
The inequalities \(t\le h_i\) for \(i\in Q\setminus P\) are valid.
Tightening all of them gives parent set exactly \(P\) if \(t=0\)
and exactly \(Q\) if \(t=1\). Conversely either layer satisfies
all equalities. Both layers are attained by choosing a total order
placing precisely that layer's parents before \(v\) and orienting
the base skeleton consistently with the order. To isolate \(P\)
alone, fix \(h_i=0\) for all \(i\notin P\) in the first stage.

## 2. Proving an edge

Fix the common lower bits of \(x\) and \(y\) outside \(\mathcal C\).
For \(S\in\mathcal C\), on the \(P\) layer the pair
\((b_D(S),a_D(S)-b_D(S))\) is \((a_D(S),0)\); on the \(Q\) layer
it is \((1,a_D(S)-1)\). The linear readings
\[
r_P=b_D(S)-t,\qquad r_Q=a_D(S)-b_D(S)+t
\]
read their own layer's lower bit and give zero on the opposite
layer. They satisfy \(0\le r_P\le1-t\) and \(0\le r_Q\le t\).
(The singleton imset coordinate is the constant 1, so these
inequalities can be written using linear maps throughout.)

Tighten the lower or upper bound of each reading according as the
corresponding endpoint's lower bit is zero or one. These equalities
select exactly \(x\) from the \(P\) layer and \(y\) from the \(Q\)
layer. Within either layer the entire lower imset specifies the
upper bits by the universal-neighborhood identity. All of these
imset generators at equality therefore give exactly the segment
\([x,y]\), which is a face of the original polytope. Its two
different tag values show it is an edge.

## 3. At most two, and the intrinsic distance gap

Let \(Q=V(H)\). Take the sink lift of \(y\)'s base DAG as a
middle point. Its lower imset is the same as \(y\)'s and agrees
with \(x\) on all base sets inside \(P\), exactly those outside
\(\mathcal C\). The theorem supplies both edges to this sink
lift. If \(x,y\) are nonadjacent in the exact-\(P\) face, there
cannot be an ambient edge, since restricting an ambient edge to
an ambient face that contains it preserves that edge.

For an illustrative paper corollary, let \(H\) consist of \(k\ge2\)
disjoint three-vertex paths and put one endpoint of each path in
\(P\). The anchors exist because another component supplies a
nonneighbor. The only varying lower bits are the \(k\) independent
collider triples. They can be realized in all combinations in the
\(P\) layer by reordering each path's center and other endpoint
after \(v\). Every upper coordinate is either fixed by \(P\) or
copies its lower coordinate. So the exact-\(P\) face is affinely a
\(k\)-cube. Its opposite corners have intrinsic distance \(k\)
and ambient distance exactly two. The general exact-face and
distance statements are Lean checked; the identification of
this illustrative cube is supplied by the paper argument here.

A connected-base example uses the path
\(0-1-2-6-5-4-3\), a universal \(v=7\), and \(P=\{0,3\}\).
Hold \(0\to1,\ 3\to4,\ 2\to6,\ 5\to6\) fixed and choose the
directions of \(1-2\) and \(4-5\) independently. The two choices
toggle just the colliders at 1 and 4. Keep \(P\) before \(v\) and
all other base vertices after it. The four imsets form a
midpoint rectangle; opposite corners are nonadjacent and reach
one another in two edges by the theorem. Independent enumeration
confirms this in the 451-vertex imset polytope.
 
An independent integer-certificate check reproduces 924 edges
over 312 nested pairs for two disjoint 3-paths, 130 over 20 pairs
for the 5-cycle, and 178 over 47 pairs for the 5-path. These counts
can repeat an edge under different layer choices. These computations
are separate from the proof. The two-step condition applies to
some connected bases but does not settle the general diameter-two
problem or unrestricted one-step entry into marked sink faces.

Related literature: [Restadh](https://arxiv.org/html/2302.03647#S2)
on diameter and [Linusson–Restadh–Solus](https://arxiv.org/abs/2209.07579)
on fixed-skeleton edges. A targeted literature and public code search
did not locate the exact anchored-layer theorem or a Lean proof; this
does not establish publication priority.
