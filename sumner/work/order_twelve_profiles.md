# Order-twelve centroid profiles and a limit at order thirteen

At order twelve, a host outside the degree band \([8,13]\) and of minimum
semidegree at least four has a vertex with outdegree \(4\) to \(7\) after
possibly reversing both digraphs. If every score is at most \(11\), the deficit
from \(11\) is \(242-231=11\). Each exceptional score outside \(\{10,11\}\)
contributes at least two, so there are at most five exceptional vertices.
The dense-leaf case has at least six leaves after the Dross–Havet reduction.
Otherwise there is a host vertex of outdegree \(12\) to \(17\).

A tree vertex of degree at least five either satisfies the mixed degree bound
or is pure. In the pure case its at least five branches need at most
\(\max(11,22-10)=12\) positions, and one of the two host vertices has enough
neighbors in the required direction. This leaves degree at most four. At a
mixed vertex, the checked mixed-branch-excess theorem leaves only profiles
whose total excess exceeds the degree. At a centroid the branch sizes are
at most six.

The finite integer certificate in OrderTwelveProfiles.lean covers every such
centroid profile at either host score or after at most two branch moves.
For a move into a branch of size \(b\le6\), the first entry of the opposite
side at the new root is \(12-b\). All other branches are inside the old
branch and have size less than \(b\). The certificate checks all signed
partitions with these conditions, without enumerating any trees or tournaments.

## A one-root obstruction at order thirteen

Take the tree with arcs \(0\to1,7\), \(1\to2,4,6\), \(3\to2\), \(5\to4\),
\(7\to8,10,12\), \(9\to8\), and \(11\to10\). It has six leaves, seven
nonleaves, and satisfies the mixed degree and mixed branch excess restrictions.
The sinks \(2,4,8,10\) each have indegree two and outdegree zero. Each must
belong to any heart. Their connected hull has seven vertices, so this tree
has no four-vertex heart.

Using the general smaller-order \(2b-2\) bound on a branch of size \(b\), the
root-score windows in a 24-vertex host are as follows.

| Root | Out-branches | In-branches | Window |
|---|---|---|---|
| 0 | 6, 6 | empty | 16–23 |
| 1, 7 | 2, 2, 1 | 7 | 5–11 |
| 2, 4, 8, 10 | empty | 11, 1 | 0–3 |
| 3, 5, 9, 11 | 12 | empty | 22–23 |
| 6, 12 | empty | 12 | 0–1 |

For a fixed side, packing branches in decreasing order minimizes this capacity.
Indeed for adjacent branches of sizes \(a\ge b\), the excess
\(\max(a,2a-2)-a\) is at least the corresponding excess for \(b\), so
placing \(a\) first can only improve the two-step capacity. Grouping branches
cannot improve the resulting bound. Any group of order \(s\ge2\) can be split
into its branches within the old group's \(2s-2\) positions.

Make the host core on vertices \(0,\ldots,21\) oriented cyclically with forward
differences \(1,\ldots,10\) modulo 22, and orient the antipodal pairs from their
lower-numbered endpoint to their larger-numbered endpoint. Its scores are
eleven copies each of 10 and 11, with the 11s at \(0,\ldots,10\).
Add two vertices \(a,b\), direct \(a\to b\), and make every ordinary vertex
beat both, except that \(a\) beats \(0,1,2\) and \(b\) beats \(3,4,5,6\).
The full scores are \(4^2,12^{18},13^4\), all absent from the windows.
After deleting at most one vertex the ordinary vertices still have a directed
cyclic ordering with consecutive gaps at most two. Each surviving added
vertex has an in- and outneighbor among the ordinary vertices. Thus the host
is 2-strong.

The witness embeds by a different mechanism. Embed the seven nonleaves in
the 22 ordinary vertices using minimum semidegree at least eight there.
Every ordinary vertex has full-host indegree at least 10 and outdegree at
least 12. At most six neighbors are used by the core. Each of the four
source leaves therefore has at least four choices, and each of the two sink
leaves has at least six. A subset of at most four leaves satisfies Hall from
any one candidate set. A subset of at least five includes a sink leaf and
has at least six choices in its union. This separates the bare one-root
branch-window method from a leaf-matching argument with an embedded core.
