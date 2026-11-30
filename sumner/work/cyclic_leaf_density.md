# Cyclic tournament blocks in the Sumner leaf-density range

Let \(D\) be an oriented tree on \(n\) vertices with \(k\) leaves and \(n+4\le3k\). Let the tournament have three nonempty cyclic parts with sizes \(A\ge m\ge b\) and total \(2n-2\). Assume Sumner's embedding statement at every smaller order. Then \(D\) embeds.

If \(b\le k\), mixed-leaf absorption removes \(b\) leaves and the smallest block. Reserve one additional host vertex per removed leaf in the block on the appropriate side of the smallest block. After embedding the remaining forest, the removed leaves can be sent injectively into the three reserves. Since \(3b\le2n-2\) and \(b>0\), we have \(n-b\ge2\).

Suppose \(b>k\), so \(3b\ge n+7\). Color the tree cyclically, advancing one color along each arc. A cyclic rotation of all tree colors preserves the edge directions. A tree class of size \(h\) has at least \(2h+1-n\) leaves, since its vertices have disjoint edge incidences and each nonleaf has degree at least two. Every class has size at most \(n-1\).

To move selected leaves of one color into their parents' colors, assign each recipient as many as \(t\) possible new leaves, where \(t\) is the total moved. A recipient that initially has \(u\) vertices can accommodate these if its capacity is at least \(u\) and at least \(u+2t-1\). Its same-color edges are pure stars, since the original color of every moved leaf is the same. A pure star with \(r\) leaves uses at most \(2r\) host vertices. The other centers need one vertex each. When the receiving class gets any leaves, this gives the stated \(u+2t-1\) bound. A sharper bound is \(\max(u+t,2t)\), since one can embed the stars first and fill the remaining isolated centers afterwards.

If at most one tree class exceeds \(b\), rotate a largest class of size \(h\) to the largest host block. The other classes fit their blocks. If \(h\le A\), all arcs go across blocks. If \(h>A\), move \(t=h-A\) leaves of the largest class into their parents' colors. There are enough because \(2n-2\le3A\) implies \(n\le2A+2\le h+A+1\), so \(t\le2h+1-n\). For either recipient with initial size \(u\), we have \(u+h\le n\), which gives
\[
 u+2t-1 \le n+h-2A-1\le 2n-2-2A=m+b-A\le b.
\]
This argument permits a strict gap between the two smaller block sizes.

If two tree classes exceed \(b\), let their sizes be \(x\ge y>b\). The third class has size \(z=n-x-y<b\). Each large class is at most \(n-b-1\le A\). If \(m\ge x\), one of the two rotations placing a large class in the largest block places the other in the middle block. Both large classes then fit.

Assume \(m<x\). If the class of size \(y\) has \(y-b\) leaves, rotate the class of size \(x\) to the largest block and move \(t=y-b\) leaves of the smaller large class. The smaller large class now occupies \(b\) vertices. The minor receiving class needs at most \(z+2t-1\le n-2b-1<b\) vertices. The largest block needs at most \(x+2t-1\le2n-3b-2\le A\), because \(m<x<2b\).

It remains to consider \(\ell_y<y-b\), where \(\ell_y\) counts leaves of the class of size \(y\). Call a vertex of one large class pure if all its neighbors belong to the other large class. For the class of size \(x\), every nonpure vertex gives a distinct tree edge between the classes of sizes \(x\) and \(z\). These edges avoid the class of size \(y\), which is incident with at least \(2y-\ell_y\) edges. Therefore the class of size \(x\) has at least \(y-z+1-\ell_y\ge b-z+2\) pure vertices.

Rotate the class of size \(y\) to the largest host block. Let \(s\) be the capacity assigned to the class of size \(x\). If \(x\le s\), the original coloring fits. Otherwise recolor \(t=x-s\) pure vertices into the class of size \(y\). There are enough because \(t\le n-2b-z-1<b-z+2\). All cross-block arcs still go in the cyclic direction. The subgraph assigned to the largest block is a forest on \(n-z-s<n\) vertices. By induction and forest completion it embeds there if \(2(n-z-s)-2\le A\). This inequality holds if \(s=m\), or if \(s=b\) and \(m\le b+2z\).

Finally, suppose \(s=b\) and \(m>b+2z\). Rotate instead so the class of size \(x\) maps to the largest block. The class of size \(y\) then maps to the middle block and the minor class maps to the smallest. If \(y\le m\), the original coloring fits. Otherwise move \(y-m\) pure vertices of the class of size \(y\) into the largest block. The symmetric incidence bound gives at least \(x-z+1-\ell_x\ge x-z-b+2\ge y-m\) pure vertices, since \(\ell_x\le k<b\) and \(m>b+2z\). The required forest now has order \(n-z-m\) and fits by the middle-block inequality.
