# Finite Property P prefixes: exact extendibility via safe residues

Status: written theorem + computational checks; no Lean certification, no novelty or priority claim. Free variant, not a resolution of #12(iii).

## Specification
For a finite set F of positive integers, P(F) means a ∤ b+c whenever a<b<c are in F (the distinct reading, equivalent to the obstruction predicate of Erdos12.IsGood). Put L=lcm(F), with L=1 for F empty. A residue 0≤r<L is safe if for every a∈F, a∤2r and for every b∈F with a<b, a∤(r+b).

**Theorem (written):** F is an initial segment of an infinite positive Property P set iff P(F) and a safe residue exists. In particular this is a decidable finite criterion. All added elements are strictly greater than max F; no diagonal condition is imposed on original F itself.

## Proof
Necessity: in any infinite extension, infinitely many elements above max F lie in one residue class r mod L, by finite pigeonhole. For each a∈F, taking two distinct such elements gives a∤2r. Taking one such element and any b∈F above a gives a∤r+b. Internal P(F) follows by restriction.

Sufficiency: maintain (F,L,r) with L positive, every element of F dividing L, 0≤r<L, P(F), and safe(F,r). Choose x=r+3L (hence x>2L≥max F). Set G=F∪{x}, M=lcm(L,x), and s=(x+L) mod M. Old triples remain valid. A triple ending in x with old a<b is valid by a∤r+b. For every old a, s≡x≡r mod a, so a∤2s and a∤s+b for old b>a; for b=x, a∤s+x follows from a∤2r. For the new modulus x, s≡L mod x, so x∤2s because 0<2L<x; there is no member of G larger than x. Thus P(G), safe(G,s), and the divisor invariant hold. Iterate by natural-number recursion; the union is infinite by strict growth and each triple lies in some finite stage. This proves the reverse implication unconditionally. Empty F uses L=1,r=0.

## Pyramid → bridge → clone → reflect
Pyramid: exact finite predicates, modular invariance, finite pigeonhole. Bridge (written): one-step state transition plus induction. Clone plan: the same architecture may work for other forbidden linear forms, but no crossed hypotheses or proof status are asserted; the new-modulus bound and mixed constraints must be rederived. Reflection: enumerate residues only for bounded finite controls; no computational test is an infinite proof.

## Controls and exact wall
Positive: F={3,6}, r=1 works; perturbation r=0 fails. F={2} admits a one-step extension {2,3} and even {2,3,4}, yet cannot extend infinitely: 2 divides 2r for every r. Strict boundary x>2L matters: L=1,x=2 would make x divide 2L. Empty F included. Heuristic null: one-step extendibility does not imply infinite extendibility. The companion script checks every valid subset of [1,10], every safe residue there, and seven steps of the constructive recurrence. The written theorem does not settle whether every P(F) with min F≥3 has a safe residue, nor the reciprocal sum question; no density-to-pointwise inference.

## Lean closure plan (not implemented or certified here)
Define FiniteP and SafeResidue over Finset Nat, require positivity; state iff for existence of an infinite Set Nat with F included and all external points larger than all F points, plus the exact triple condition. Prove divisor/mod transport, one-step lemma, recursion and union triple localization; necessity by infinite pigeonhole on Nat residues. Reuse repository toolchain; warning-as-error exit 0, zero reachable sorry, standard axioms, exact-head CI and independent replay required before promotion. No placeholder proof or registry submission.

## Sources and scan
- Exact inspected FC file: https://github.com/Svyable/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/12.lean (blob 2f40ecbc4f012fb1bc23b7666a8849aee279d18f).
- Erdős–Sárközy (1970), DOI https://doi.org/10.1112/plms/s3-21.1.97 ; historical Property P definition.
- Prior claim for #12(iii): https://erdosproblems.ai/wiki/problems/integer_sequences/E0012/claims/2026_11_11_howe_huffman_kohlmeyer_kruer ; not independently checked, not our target.
- Palomar recent JSON https://data.palomar-registry.org/recent.json: exact phrase finite-to-infinite and Property P yielded no match in the accessed snapshot; not a full historical registry or novelty clearance. Repo search for SafeResidue and extension PRs yielded no matches. Literature search not exhaustive. No Palomar action.
- Base 90c86c9e88a24e0ae35f2e4d26bb1b5e816d540e.
