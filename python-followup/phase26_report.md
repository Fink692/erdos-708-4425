# Phase 26 of Erdős Problem 708

## Restricted interval hinges

Write V for the light score, K for the number of positive exceptional bases at a prefix site, and S for the full score. In the notation and hypotheses of Phase 25, the sum of (S-c)_+ on [1,M] is bounded by the sum of (S-1)_+ on any interval of length M in each of these cases, for a sufficiently small absolute light cap.

* At c=23/8=2.875, exceptional weights are zero or one, with unrestricted multiplicity and no sparsity hypothesis.
* At c=3, positive exceptional weights may vary in [23/25,1], with unrestricted multiplicity.
* At c=74/25=2.96, up to three arbitrary positive exceptional weights per source are allowed. As before, the conclusion also pays just the eligible sources in a general profile.

Run `py -B phase26_verify.py track-two`. All constants use gmpy2.mpq.

### Mass reductions

Below three delete increments above M/6. A source affected by deletion has at most two bases, hence no bill. For X=M/6 the number of retained bases is at most pi(X)<=2X/3. For X<3 this follows by inspection, and for integer n>=3 the count of 2 and odd integers from 3 to n is at most (n+1)/2<=2n/3. Flooring the prefix counts loses at most one unit per base, even for a scaled multi-step profile, since its increments sum to at most one. At c=3 use the Phase 25 deletion above M/30 and relative mean bound 29/30 instead.

For c<3 take mass cutoff m=5/4. At c=3 take m=11/10. Above the cutoff scale the trimmed profile to mass m. Put eta=3-c. By the Phase 25 separate-convexity and elementary symmetric bound, the prefix mean of min(S,c) exceeds one by at least
`m-1/9-eta*m^3/6-(1-eta)*m^4/24-1` below three. At three replace m-1/9 by 29m/30. Scaling back only increases the truncated mean. The target total score is at least the prefix total. These facts imply the entire hinge in this branch. The exact margins for the three cases in the order above are 1355/147456, 559/240000, 65/2304.

Write kappa=1/10000, t=kappa/64 and H=1+8t. Light mass at least H is covered by the Phase 22 high-light-mass comparison at 2+kappa. Henceforth total mass is below m and light mass below H. Insert lights first, followed by exceptions in increasing activation order. For a positive lower bound b the first-positive powers have reciprocal sum at most L=m/b.

### A third activation pays the entire excess count above three

At a source with K>=4 assign K-3 to its third-smallest dividing activation P. Put T=M/P. Each such source has two earlier powers and K-3 later powers. Put into Q all earlier activations q with 2qP<=T. Both earlier witnesses belong to Q, since the other earlier power is at least two and any later one is at least P. Put B=sum_Q 1/q. Charging triples consisting of an unordered earlier pair and one later power bounds the prefix bill by T B^2 (L-B)/2. This remains true if unrelated target sites have extra activations.

On target multiples of P count the Q witnesses by N. For each q the main term T/q is at least 2P, so its floor is at least (T/q)/D with D=1+1/(2P). For two distinct candidates T/(qq')>=2, since the smaller is <=P. Their interval count is at most 3T/(2qq'). Thus sum N>=TB/D and sum N(N-1)<=3TB^2/2. Cauchy-Schwarz gives at least TB/[D(1+3DB/2)] sites with a witness. On each, the insertion of P pays at least 2b-1. An empty Q costs zero. Since P>=5, the ratio of bill to increment is bounded by

    (11/10)(1+33B/20)B(L-B)/(2(2b-1)).

The verifier covers [0,L] by 1024 closed intervals and bounds each positive factor at its larger endpoint value. This gives upper prices 0.462819612 and 0.491907052 respectively.

### The remaining three contributions

Keep the largest min(3,K) contributions, whose sum is A. The remaining bill is at most (A+V-c)_+. For K>=3 prepay up to delta=eta+1-b+kappa of this bill at the middle activation of the three selected terms. For fixed P, eligible earlier q satisfy qP<=T, hence q^2<=T. With B their reciprocal sum and z=1/P, target witness counts have first moment >=TB/(1+z) and second factorial moment <=2TB^2. Prefix assignments need both an earlier and a later witness and number at most TB(L-z-B). Dividing by the target union lower bound gives the price per unit prepayment

    (1+z)(1+2(1+z)B)(L-z-B)/(2b-1)
    <= (1+2(1+z)(L-z))^2/(8(2b-1))
    <= (1+2(L+(L-1)^2/4))^2/(8(2b-1)).

The inequalities complete squares. Each payer has one activation and all insertions are in this same order. Counting a prefix site once for each possible earlier and later witness can only overcharge.

Divide the remaining special balance equally among the three selected payers. For weight a>=b its share x satisfies V>=2+kappa-2a+x whenever positive, since c+delta-a-2>=2+kappa-2a. Also x<=(a+V-1-(1-b+kappa))_+/3. For K=1,2 assign to the largest payer, so x<=(2a+V-c)_+ and the same necessary light lower bound holds. Use the diffuse hinge at K=0.

Apply the Phase 25 fixed exact-payer comparison (section “Uniform comparison on one exact payer class”). Its low-mean ordered estimate is uniform o(1) from precisely this necessary light lower bound. On its high-mean classes, write U<=H for the truncated light mean and j=min(a,(a+U-1)_+). Here j>=4t. The special envelope at U is at most j/3 if unsaturated and at most Hj/(3b) otherwise. For the nonspecial envelope, if U>=1 its ratio is at most (2+H-c)/b. If U<1 and the envelope is positive its ratio (2a+U-c)/(a+U-1) increases with U (derivative has sign c-1-a>0), hence is at most its value at one. The exact class concentration and source/target count errors are uniformly o(1), so adding 0.001 to the larger ratio suffices for small enough light cap. The envelopes are taken in pointwise maximum for each payer. The combined bounds on each exceptional insertion are 0.992152461 and 0.993869336 (rounded upward). The separate diffuse insertion pays the light-only branch.

### Three arbitrary positive exceptions

Use b=157/200 and c=74/25. An activation here means the first power reaching b; put primes with no such power last. Only sources whose three selected weights all reach b incur the middle-activation prepayment, now capped by eta+kappa. The same squared bound applies with L=m/b, since increments through each activation contribute at least b/P to reciprocal mass.

Use exactly the Phase 25 split: after prepayment share the special bill over the two largest payers; elsewhere charge the largest, or the diffuse hinge at c-12t when a<=4t. In a nonspecial source the sum of the other weights is <=a+b and c-b>2+kappa. On special sites the sum of the other two is <=1+a for either of the two largest. These inequalities imply the same necessary light lower bound. The high-mean nonspecial envelope when positive has gap below j at least min(c-b-a-U,c-b-1-a)>=c-b-1-H, hence ratio <=1-(c-b-1-H). The special ratio is at most max(1/2,H/(2b)), by the two-way split and cap of one on each other weight. Adding the same 0.001 for uniform errors and the middle prepayment gives total at most 0.993192263. The Phase 25 low-mean proof and exact valuation summation apply with the same kappa,t. There is no bound on the global number of exceptional primes in any of the three results.
