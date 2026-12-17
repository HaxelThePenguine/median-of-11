# Why the median of eleven needs 25 comparators

Suppose a network could select the median with 24 gates. We will remove one input and at least three gates, then do it again. The resulting network would have at most 18 gates on nine inputs. The certificate and rank symmetry rule out all surviving ranks.

Let $C(n,r)$ denote the minimum size of a fixed sequence of compare-exchanges selecting rank $r$ in ascending order on a fixed output wire. We allow either orientation at each gate and let the designer choose the output. The [25-gate witness](../median11_25.json) uses the standard orientation and output wire 5, counting from zero.

## The deletion inequality

For $1<r<n$, write $H_s$ for the binary inputs with exactly $s$ ones. If **one** of the two layers $H_{n-r}$ and $H_{n-r+1}$ contains at least four zeros and four ones in each row, then

$$
\boxed{C(n,r)\ \ge\ 3+\min\{C(n-1,r-1),\,C(n-1,r)\}.}
$$

The minimum accounts for a choice we cannot make in advance. The wiring guarantees a long route for some extreme. It could be a minimum, leaving rank $r-1$, or a maximum, leaving rank $r$. The proof has to cover both.

## Why one selected bit fixes every wire

On binary inputs the bit of rank $r$ is zero exactly when there are at least $r$ zeros. Put $w=n-r$. The selected bit changes from zero on $H_w$ to one on $H_{w+1}$. For the median of eleven these are the inputs with five and six ones.

Each gate computes a minimum and a maximum. Increasing one input bit cannot decrease any output bit, and the total number of ones is preserved. If $y$ adds one bit to $x\in H_w$, the output vector has exactly one extra one. The selected wire $q$ must account for it. Writing $F$ for the network and $e_q$ for the unit vector at $q$, we have

$$
F(y)=F(x)+e_q.
$$

For example, consider the median of five. The two outer rows have weight two. Each reaches the same weight-three row by turning on a single bit.

$$
11000\ \longrightarrow\ 11100\ \longleftarrow\ 10100.
$$

Subtracting $e_q$ from $F(11100)$ gives **both** lower outputs. Thus $F(11000)=F(10100)$ on all five wires. Each arrow marks a change to the input.

Any two rows of weight $w$ can be connected by moving one occupied position at a time to a missing target position. Each move has a common upper neighbour as in the example. Hence the lower layer has one output vector, and the upper layer has that same vector plus $e_q$. The five-bit example illustrates this identity alone. The extra balance condition enters next.

## Where the third gate comes from

Call the original inputs feeding a wire its support. Initially it is a singleton. Each gate gives both outgoing wires the union of the incoming supports. If every bit on the support is zero the wire is zero, and similarly for one.

On our chosen layer, any set of at most four input positions can be filled entirely with zeros or entirely with ones. In either case we can fill the other positions to reach the prescribed weight. So a wire with support of size at most four **cannot be finished**. Its value still varies within a layer on which every final wire must be constant.

Now stop at the first gate $g$ that touches a previously used wire $a$. Such a gate must exist, since disjoint gates alone would leave every support of size at most two. Let $h$ be the earlier gate on $a$. If $h$ sent its smaller value to $a$, place a unique global minimum at one of its inputs. Otherwise place a unique global maximum there. That extreme crosses $h$, waits on $a$, and crosses $g$.

Before $g$ the gates were disjoint, so its two incoming supports have size at most two each. The outgoing wire carrying the extreme has support of size at most four. It must therefore be touched again. The extreme stays there until that third encounter.

The two tests use different inputs. The binary assignments force a later gate to exist in the fixed wiring. A strict extreme then follows that wiring through the gate.

## How to delete a moving value

Insert a sentinel smaller than every ordinary value. A gate that encounters it always sends it to the minimum port. The other value simply continues along the maximum port. Erase that gate and transfer the ordinary wire's label to the port where its value emerges. Keep every gate that misses the sentinel, using the current labels. The same procedure works with the ports reversed for a largest sentinel.

For instance, take three physical wires carrying $(a,-\infty,b)$ and gates $(0,1)$ followed by $(1,2)$, with the smaller value going to the first port. After the first gate the state is $(-\infty,a,b)$. The reduced network keeps just one comparison, between the labels of $a$ and $b$. The label of $a$ now represents physical wire 1.

At every step the labels give a bijection from ordinary physical positions to reduced wires. Its updates depend only on the sentinel's sign and the gate list. Thus the selected output maps to a fixed reduced wire. Removing a route of length $d$ from an $m$-gate network leaves exactly $m-d$ gates. The three-wire example has $d=1$. For the extreme chosen at the first wire reuse on a balanced layer, $d\ge3$. Thus $m-3$ is at least the cost of the surviving rank, which proves the inequality.

## Applying the inequality twice

Complementing every bit and reversing every gate orientation exchanges ranks $r$ and $n+1-r$ at the same cost. In particular $C(10,6)=C(10,5)$. The weight-five layer works at both widths. At width eleven it has six zeros, and at width ten it has five. It is the lower boundary for rank six on eleven inputs and for rank five on ten inputs. Therefore

$$
\begin{aligned}
C(11,6)&\ge 3+C(10,5)\\
       &\ge 6+\min\{C(9,4),C(9,5)\}\\
       &\ge 6+19=25.
\end{aligned}
$$

Only the last inequality uses the finite exclusions. The [rank-four transcript](../certificate/9-4.gz) has 167,917 nodes and the [rank-five transcript](../certificate/9-5.gz) has 171. Each excludes every network of at most 18 gates, using previously checked smaller-width bounds. The [replay rules](certificate-format.md) explain how a checker verifies coverage of all possible next gates.

There is also a short check on the rank-five case. At width nine, $H_4$ has four ones and five zeros. The two reduced ranks on eight inputs are dual, so the [eight-wire bound](../certificate/8-4.gz) gives $C(9,5)\ge3+C(8,4)\ge3+16=19$.

For rank four, the available eight-wire bounds give only $3+\min\{14,16\}=17$. To see why the search goes further, suppose there were 18 gates. Deleting a maximum leaves rank four and must retain at least 16 gates, so a maximum can meet at most two. Deleting a minimum leaves rank three and must retain at least 14, allowing four encounters. The third gate on a minimum's route is therefore compatible with this budget. The rank-four transcript rules out the remaining cases.

The [Lean proof](../formal/Median11/LowerBound.lean) uses both nine-wire replays directly and spells out both ten-wire ranks.

## Why binary inputs suffice

Monotonicity extends the selected bit from the two boundary layers to every binary input. On ordered values, replacing each value $v$ by the bit $\mathbf{1}_{v\ge t}$ commutes with every gate and with taking an order statistic. If the reported value and the true median differed, the larger of them would be a threshold separating the two. This also handles ties and justifies adjoining a strict sentinel. In the other direction, any two distinct ordered values realize the binary test.

The [witness checker](../verify.py) evaluates Dobbelaere's network on all $2^{11}$ binary inputs. This gives the matching upper bound. The [manuscript](../paper/main.pdf) proves the replay rules, and the [formalization guide](formal-verification.md) identifies the kernel-checked theorems.
