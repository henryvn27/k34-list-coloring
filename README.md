# The sharp three-list request guarantee on K₃,₄

Give each vertex of the complete bipartite graph K₃,₄ three distinct available colors. For any nonempty set of vertices requesting one of their available colors, there is a proper list coloring that honors at least half the requests. Two adjacent vertices requesting the same color show that half is best possible.

This treats exactly the case (m, n, t) = (3, 4, 3) of [Bennett et al., Question 1.5](https://doi.org/10.61091/cn237-09). Their Theorem 1.8(iii) gives the bounds 1/3 and 1/2 for this case. We do not claim priority or peer review.

[Paper (PDF)](paper.pdf) · [Lean proof](formal/modules/FlexK34Dispatch.lean) · [Verification](verification.md)

Conjecture Lab used AI to develop and formalize the proof. Henry Van Ness configured the lab and approved this release.

[Conjecture Lab public index](https://github.com/henryvn27/conjecture-lab-research) · [Read the paper on the portfolio](https://henryvanness.com/conjecture-lab/papers/k34-flexibility) · [Portfolio verification page](https://henryvanness.com/conjecture-lab/papers/k34-flexibility/verification)

<details>
<summary>Paper preview: first two pages of four</summary>

![Page 1 of the paper: theorem, sharpness witness and palette criterion](previews/page-1.png)

![Page 2 of the paper: lower-bound counting and cases](previews/page-2.png)

</details>
