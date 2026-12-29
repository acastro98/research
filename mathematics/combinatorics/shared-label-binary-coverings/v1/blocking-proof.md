# A sufficient binary blocking estimate for Section 3

Use vector dimensions. Let V be binary of dimension d+k with d at least
three and k at least two, and write N=2^d. Suppose S consists of nonzero
points, meets every k-space and has size strictly less than 5N/2−1.
Then S contains all the nonzero points of some (d+1)-space. This weaker
estimate suffices where the manuscript invokes Govaerts and Storme, since
there the set has size at most 5N/2−3.

**Representatives.** Grow an S-free (k−1)-space R one dimension at a time.
Even at the last step there are 4N−1 nonzero cosets of the current span,
more than the size of S. Over the binary field, adjoining a representative
of an empty coset adds precisely that coset. Split V=Z⊕R with |Z|=2N.
Each nonzero z in Z has a representative (z,r) in S, by applying the
hypothesis to R+⟨z⟩. Put e=|S|−(2N−1), so 0≤e<N/2. All but at most e
nonzero indices have just one representative. Call these singleton indices
and zero good. Write g(z) for the second coordinate of the representative
on a good nonzero index, and g(0)=0.

**Additivity on good triples.** Take a,b,a+b good. Degenerate triples
already satisfy additivity. Otherwise a,b are independent. If the defect
δ=g(a)+g(b)+g(a+b) were nonzero, take a hyperplane J in R not containing
δ. The zero space works for dim R=1. The span of J, (a,g(a)+δ) and
(b,g(b)+δ) has dimension k. Its three nonzero projections have fibres
differing from the unique representatives by δ modulo J, including at a+b
where the shifts cancel. The zero fibre lies in R. This k-space misses S,
a contradiction.

**Extension.** For any x in Z put G(x)=g(t)+g(t+x) for good t,t+x.
Such pairs exist since 2e<2N. For two choices t,s choose c with
c,c+x,c+t,c+s all good, possible since 4e<2N. Then

    g(t)+g(c) = g(t+c) = g(t+x)+g(c+x)

and the same holds with s. Hence G is well defined. Taking t=0 shows
agreement on good inputs. Choosing t,t+x,t+x+y good gives
G(x)+G(y)=G(x+y) by cancellation. Thus G is linear.

**Completion.** The invertible linear change (z,r) ↦ (z,r+G(z)) sends
the singleton representatives into H=Z⊕0. In the new coordinates at most
2e≤N−2 points of S lie outside H, since the multiple fibres contribute at
most e first representatives and e further points. If a nonzero point
of H were missing, start with its line and grow a space P missing S,
keeping P∩H equal to that line. At each dimension i from 1 to k−1,
the number of P-cosets outside P+H is

    2^(d+k−i) − 2^d ≥ N,

since dim(P+H)=i+d. Only points outside H can meet them. An empty coset
therefore extends P by one dimension without enlarging P∩H. At dimension
k this contradicts the hypothesis. Thus H off zero is contained in the
transformed set. Undo the change of coordinates.
