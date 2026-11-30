# A host that separates the split and leaf-matching arguments

Take a tournament on 142 vertices with two parts of size 71. Inside each part use the regular cyclic tournament. Reverse 22 cyclic diagonals of the complete cut between the parts. The internal labelings and the choice of diagonals are fixed by the script below.

For each vertex, consider its outgoing and incoming neighborhoods as two signed rows. Join rows of different vertices when their union has fewer than 72 vertices. Of the 284 signed rows in this host, exactly ten unordered pairs conflict. Two colors suffice, and the minimum semidegree is 57. The program checks all pairs, each host arc, and the complete coloring.

For the tree with a 24-vertex path core and two leaves at each core vertex, the greedy core embedding leaves at least $57-(24-1)=34$ choices at every signed parent. Any deficient Hall set would have its entire union, together with the used core, on at most 71 host vertices. Thus distinct parents in the set cannot use rows of the same color. A parent cannot contribute both orientations to the deficiency, since these two rows cover every unused vertex. With only two colors and at most two leaves per signed parent, the Hall set would have size at most four. But each of its leaves has at least 34 choices. This proves the embedding for every orientation of this tree.

The experiment was found by testing antidirected combs for which the single-vertex and basic anchored-arc capacity tests fail. Pinning the parent of a largest signed group strengthens the positive test. If the other groups have size at most $J_2$ and the tree has $m\ge2$ nonleaves, $m-1+2J_2\le57$ suffices on this same host. The general statement is in `sumner/SignedRowColoring.lean`.

Reproduce the host and the two-color certificate with `python3 sumner/scripts/signed_row_example.py`.
