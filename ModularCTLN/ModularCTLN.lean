import ModularCTLN.ModularBasic
import ModularCTLN.DisjointUnionMemory
import ModularCTLN.FeedforwardExclusion
import ModularCTLN.CyclicUnionCPG
import ModularCTLN.QuadrupedTightClosure
import ModularCTLN.NormalResolvent

/-!
# ModularCTLN — Root Module & Standard-Axiom Audit (Paper 5)

Imports all six Paper 5 formalization modules (`ModularBasic`, `DisjointUnionMemory`,
`FeedforwardExclusion`, `CyclicUnionCPG`, `QuadrupedTightClosure`, `NormalResolvent`)
and audits `#print axioms` for every headline theorem to certify that dependencies stay
strictly within Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

-- === Core Headline Theorems (Spec Section 4) ===
#print axioms ModularCTLN.full_c2_bound
#print axioms ModularCTLN.cross_module_nonedge_lower_bound
#print axioms ModularCTLN.cross_module_nonedge_eq_iff
#print axioms ModularCTLN.disjoint_union_global_robustness
#print axioms ModularCTLN.disjoint_union_optimal_delta_eq
#print axioms ModularCTLN.two_block_feedforward_excl
#print axioms ModularCTLN.three_block_chain_farkas_excl
#print axioms ModularCTLN.cu_single_module_excl
#print axioms ModularCTLN.two_disjoint_cliques_not_posStable
#print axioms ModularCTLN.cu_two_module_excl
#print axioms ModularCTLN.cu_large_support_cw_excl
#print axioms ModularCTLN.generalized_cpg_optimal_law
#print axioms ModularCTLN.quadruped_bound_trot_global_cpg
#print axioms ModularCTLN.quadruped_bound_trot_n6_global_cpg

-- === Module 6 (Proposition 4.3: Normal Circle-Resolvent) ===
#print axioms ModularCTLN.uniformCU3Eig2_re
#print axioms ModularCTLN.uniformCU3_resolvent_dominates_mod_bound
#print axioms ModularCTLN.uniformCU3_resolvent_exact_m2
#print axioms ModularCTLN.uniformCU3_circle_resolvent_lb
#print axioms ModularCTLN.uniformCU3_normal_resolvent_excl
