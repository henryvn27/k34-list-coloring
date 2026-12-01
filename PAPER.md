# The sharp three-list request guarantee on K₃,₄
@credit Conjecture Lab
@date 30 November 2026
> Every assignment of three distinct colors per vertex of K₃,₄ and every nonempty partial unweighted request admit a proper list coloring meeting at least half the requests. Two adjacent requests for the same color show sharpness. The proof reduces the lower bound to a short left palette or five distinct qualifying triples and verifies all cases by hand.

## The question and the exact value

Bennett et al. [1, Question 1.5] ask: “Suppose 1 ≤ m ≤ n and G = Kₘ,ₙ. What is a formula for εℓ(G,t)?” Their Theorem 1.8(iii) gives bounds 1/3 and 1/2 when the left side has size three, the right side has size four through six, and t = 3. We consider only the specialization m = 3, n = 4, t = 3.

Let G = K₃,₄ have sides X and Y of sizes three and four. A list assignment L gives each vertex exactly three distinct colors, with no common palette imposed. A request is a function r on a nonempty subset D of vertices with r(v) ∈ L(v). A proper list coloring f chooses f(v) ∈ L(v) at each vertex and gives different colors to the ends of each cross edge. Same-side repetitions are permitted. Each requested vertex counts once.

**Theorem.** For every such L and r there is a proper list coloring f with at least ⌈|D|/2⌉ matches. There is an instance with two requests and optimum one. Consequently

@display εℓ(K₃,₄, 3) = 1/2.

## Sharpness

Give every vertex the same list {0, 1, 2} and request 0 at just one vertex on each side. These vertices are adjacent, so no proper coloring meets both requests. Coloring X entirely 0 and Y entirely 1 is proper and meets exactly one.

## Lower bound: the palette criterion
Put X on the side with three vertices and Y on the side with four. A left choice picks one color from each X list. Its palette is the set of chosen colors. Its score is the number of X matches plus the number of Y requests whose color is absent from the palette, counting all repetitions. If the choice extends, this score is attainable: use the request whenever available and choose any unblocked color otherwise. Each Y list blocks only the palette equal to that list, so one qualifying short palette (size ≤2) or five distinct qualifying triples suffice. “Qualifying” means score at least ceil(|D|/2). Drop one request for even |D|, since the target then stays unchanged and any coloring for the smaller domain keeps those matches. The proof below allows outside colors directly.

In counting, we may assume **no qualifying short choice**. Whenever we fix some positions and independently let each free position range over a nonempty set of allowed colors, and every choice so obtained qualifies, all those sets (including fixed singletons) are pairwise disjoint: a shared color would permit a short choice. So the product of their sizes counts distinct triples. Banning one color leaves at least two choices per free list; banning two leaves at least one. When the three left request colors are distinct, two families fixing different pairs of those requests can share only the triple of all three request colors. This is a statement about palettes, not about the assignments attaining them.

<!-- page -->
## Lower bound: counting shortcuts

- **One fixed request, one ban.** Fixing a left request different from a banned color c yields at least four triples if every resulting choice qualifies. If exactly four, both other lists contain c (and neither of their residual lists contains the fixed request). If fixing either of two left requests different from c suffices when c is avoided, this yields five triples or a short choice: equal requests give a short choice; for distinct requests a,b start by fixing a. Then fix b, change the first position to a color outside {a,c}, and choose the remaining position avoiding c. That position cannot contain a after the ban by the no-short assumption in the first family. The new palette misses a.
- **One fixed request, two different bans.** Fix a left request a. Suppose every such choice avoiding c qualifies, with c≠a. If only four triples result, both free lists contain c. If fixing a and avoiding d also suffices, with d≠a,c, put c at one free position and avoid d at the other; this qualifies and has a new palette. If instead a=d, and avoiding {c,d} with no match required suffices, do that for the new palette, which misses a.

In the cases below (k,m) gives the numbers of requests on X and Y respectively. A multiplicity pattern such as 211 means one double and two single colors on Y. A left request that is fixed is always fixed at its own vertex.

## One or three total requests


- **One request.** Fix it if on X (nine choices); ban its color if on Y (at least eight).
- **(0,3).** Ban a repeated color if there is one. Otherwise let C be the three request colors; it suffices to use at most one color from C. If some left list equals C and another meets it, put a shared color at both positions and avoid the other two colors of C at the third. If the other lists both miss C, every choice qualifies. If no left list equals C, every list has an outside-C color. Any intersection of two lists gives a short choice by using the common color there and an outside-C color at the third. If the lists are disjoint, designate one outside-C entry in each; the all-designated choice and each of the six choices changing just one entry qualify.
- **(1,2).** Ban a repeated Y color if there is one. For two distinct colors c,d, fix the left request a and ban one right color c≠a. Use the one-fixed, two-ban shortcut: if a≠d, fix a and ban d; if a=d, banning both earns both right requests.
- **(2,1).** Fix both left requests. Under the no-short assumption they are distinct, say a,b, the remaining list avoids both, and this gives three triples. If the right color is one of a,b, fix the other and ban the right color, yielding at least four triples outside the first family. Otherwise fix a, change the b position to a color different from b and the right color, and ban the right color at the remaining position. This yields at least two new triples missing b.
- **(3,0).** If any two requests coincide, all three requests give a short choice. Otherwise fix each of the three pairs in turn. The three families have three triples each and overlap only in the all-request triple, giving seven.


## Five total requests


- **(1,4).** For patterns 4 and 31, ban the most frequent color and earn at least three right matches. For 22 (colors c,d), fix a and ban a right color c≠a; use the one-fixed, two-ban shortcut, since fixing a and avoiding either color suffices when possible, and avoiding both earns four matches. For 211 (double c, singles d,e), ban c and use at most one of d,e. If two residual lists meet in s, use s there and choose at the third position avoiding c and one of d,e other than s. Otherwise the residual lists are disjoint. If d and e lie in different residual lists, exclude the combinations that choose both: at least (2·2−1)·2=6 choices survive. If they don't, all at least eight choices survive. For 1111, fix a. If a is not a right color, every choice qualifies (it loses at most two right requests). If a is a right color, its two free lists must be disjoint and omit a, since an overlap or an occurrence of a yields a qualifying short choice. They have at most three right-color entries between them; among the nine choices at most two select a right color in both free lists (the product of two nonnegative counts summing to at most three). All others qualify.
<!-- page -->
## Five total requests (continued)

- **(2,3).** For pattern 3, ban the repeated color. For 21 (double c, single d), if both left requests differ from c, apply the one-fixed, one-ban shortcut with c; if both equal c, fix both and ban d. If exactly one equals c, fix the other, a, and ban c for four triples. When a=d, banning both gives a new triple missing d. Otherwise fixing both and banning d gives a new triple containing c. For 111, write C for the right colors. Equal left requests give a short choice by fixing both. For distinct left requests a,b, if at most one lies in C, fix both for three triples and assume b is outside C. The third list omits a,b by no-short. Fix b and in the a position try each of the two alternatives u to a; for each u choose at the third position so that at most one color of C occurs (ban the other two if u lies in C, or any two if it doesn't). These palettes miss a. If they coincide as triples, the two alternatives must have exchanged positions, so repeating one alternative at both free positions gives a short choice with at most one color of C. Thus they supply two new triples. If both a,b lie in C, fix both and avoid the third color of C for two triples. The third list omits a,b by no-short. Fix a and ban C except a: the third list still has at least two choices and the other free list at least one. Likewise fixing b and banning C except b yields at least one. The three families have different intersections with {a,b}, giving at least five.
- **(3,2).** If both right requests are c and all left requests are c, use the all-c choice. Otherwise fix a request different from c and ban c for four triples. If some left request is c, the all-request choice provides a new palette; if none is c, use the one-fixed, one-ban shortcut. For distinct right colors c,d, coinciding left requests again give an all-request short choice. For three distinct left requests let A be their colors. Fixing a pair needs only one right match. If |A∩{c,d}|=0, all pairs are unrestricted and give seven triples. If the intersection has size one, the pair outside {c,d} gives two alternatives to the all-request palette, and each other pair gives at least one alternative by avoiding the missing right color. If the intersection has size two, fix each pair consisting of the outside color and one right color, banning the other right color. Each yields two alternatives, and the all-request choice also qualifies.


## Seven total requests: (3,4)
- **4 or 31.** For 4, ban the repeated color. For 31 (triple c, single d), fixing one left request while avoiding c suffices, so use the one-fixed, one-ban shortcut if at least two left requests are different from c. With at most one such request, if none equals d, the all-request choice is short and earns the d request. Otherwise fix the unique left d and ban c for four triples; banning both c,d gives a new palette.
- **22 (colors c,d).** If two left requests coincide at a color a, fix them and make the third choice avoid a right color different from a: this is short and earns two right matches. Otherwise let A be the three distinct left requests. If neither right color is in A, every fixed pair with any third color qualifies (seven triples). If exactly one, c, is in A, fix the two outside colors for three triples. Then fix c with each of those outside colors in turn, banning d; each family contributes at least one new triple apart from the possible all-request triple. If both c,d are in A, fix the outside color with each of c,d in turn, banning the other. These are two disjoint families with at least two triples each, and banning both c,d supplies a fifth.
- **211 (double c, singles d,e).** If two left requests coincide at a≠c, fix both and avoid c; if they coincide at c, fix both and avoid d,e. Either way gives a short choice. Otherwise the three left requests are distinct; call their set A. If c is not in A, fixing any pair and banning c qualifies. If any left list omits c, the three families give at least 3+2+2−2=5 triples. Otherwise write the three residual lists as {aᵢ,bᵢ}, with aᵢ the request. None of the alternatives bᵢ is in A, since a single change to another request color would give a qualifying short choice. The base and three single changes qualify. Make two changes while keeping at most one color from {d,e}: if both light colors are in A, any two changes work; if exactly one is in A, keep a request outside {d,e}; if neither is in A, choose two alternatives not displaying both d and e (not every pair among three entries can display both). This gives a short choice or a fifth triple, with only one color from A.

<!-- page -->
## Seven total requests (continued)

If c is in A, let a,b be the other left requests, and call the list at the c request the c-list.
  1. **Neither a nor b is light.** Fix a,b without restriction for three triples. The c-list omits a,b by no-short. Fix a only, change the b position to a color outside {b,c}, and choose from the c-list avoiding c and, if the changed color is light, the other light color. This avoids c and loses at most one right request, so it qualifies and misses b. Swap a,b to get another choice that misses a and contains b. These palettes supply two new triples.
  2. **One is light, say a=d.** Fix a,b avoiding c for two triples, use the all-request triple, and fix c,b avoiding d,e for another triple. For a fifth, fix b, change the d position to a color outside {c,d}, and choose from the c-list avoiding c and, if the changed color is light, the other light color. This qualifies and misses c,d, since the c-list cannot contain d: fixing a,b and choosing d there would qualify and be short.
  3. **Both are light.** Fix d,e and avoid c for two triples. The c-list omits d,e by no-short. Fix d and ban c,e for at least two triples (the c-list loses at most one entry); fix e and ban c,d for at least two more. The groups are disjoint by their intersections with {d,e}.
- **1111 (right colors C).** The condition is that the number of X matches be at least the number of palette colors in C. All requests fixed qualifies, so repetitions on X give a short choice. Otherwise let A be the three distinct left requests. Fixing any pair that includes a color outside C permits every third color. If A is not contained in C there are at least two such pairs, giving at least five triples. If A⊂C, no list can contain another vertex's request: fix the other two vertices and choose that color to get two matches with a short palette. Thus every list has at most two colors in C (its own request and the fourth color), and has an outside-C choice. The all-request palette and the three single changes to outside-C colors qualify. Make two outside-C changes instead for a short choice or a fifth triple: it contains just one color of C, the single request still matched.

These are all odd (k+m) with 0≤k≤3 and 0≤m≤4. Each case supplies one short palette or five distinct triples without a matching fallback. The argument for even domains and the two-request upper bound complete the proof.

## Reproducibility and status

The lower bound above is proved by the case analysis, not inferred from a search. A separate finite enumeration corroborated the lower bound during development; the source and kernel checks below are the reproducible basis for this release.

Lean 4.36.0 checked FlexK34.Dispatch.exactHalf against the independently written statement of the lower bound and matching upper witness. Nanoda independently checked the same export (3,177 declarations, no type errors). The proof uses only propext, Classical.choice, and Quot.sound. Lean rejected an incorrect statement and an invalid coloring, and Nanoda rejected a fabricated axiom. Both checks ran in an isolated Linux environment on Apple Silicon.

The accompanying release includes the Lean source, compiler pin, export checksum, and verification instructions. No claim of priority or peer review is made.

## Reference

[1] Timothy Bennett, Michael C. Bowdoin, Haley Broadus, Daniel Hodgins, Jeffrey A. Mudrock, Adam K. Nusair, Gabriel Sharbel and Joshua Silverman, “Maximizing Satisfied Vertex Requests in List Coloring,” Congressus Numerantium 237 (2026), 121–141. DOI 10.61091/cn237-09. Section 1.2 (p. 123), Question 1.5 (p. 124), Theorem 1.8(iii) (p. 125).
