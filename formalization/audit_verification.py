#!/usr/bin/env python3
"""Check the complete Lean build log and source admission policy.

The Lean AxiomAudit module is the proof-dependency check. This script validates
its output, full per-result audit coverage, and project/source configuration.
The report distinguishes the end-to-end ordinary-network theorem from results
outside its stated scope.
"""

import hashlib
import json
import re
from pathlib import Path


def lean_code(source):
    """Remove nested comments and string literals before checking tokens."""
    output = []
    i = 0
    depth = 0
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                depth += 1
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                i += 2
                output.append(" ")
            else:
                i += 1
        elif source.startswith("/-", i):
            depth = 1
            i += 2
        elif source.startswith("--", i):
            end = source.find("\n", i)
            i = len(source) if end < 0 else end
        elif source[i] == '"':
            i += 1
            while i < len(source):
                if source[i] == "\\":
                    i += 2
                elif source[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            output.append(" ")
        else:
            output.append(source[i])
            i += 1
    assert depth == 0, "Unclosed source comment"
    return "".join(output)


def main():
    root = Path(__file__).resolve().parent
    log = (root / "verification.txt").read_text()
    assert "sorryAx" not in log, "Admitted proof in build log"
    assert not re.search(r"^.*:\d+:\d+: (?:warning|error):", log, re.M), log
    audit = re.search(
        r"Project axiom audit passed: (\d+) safe declarations, (\d+) theorems; "
        r"only propext, Classical.choice, Quot.sound\.", log
    )
    assert audit, "Complete project axiom audit missing"
    entries = re.findall(
        r"^'([^']+)' depends on axioms: \[([^]]*)\]", log, re.M
    )
    empty = re.findall(r"^'([^']+)' does not depend on any axioms", log, re.M)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name, axioms in entries:
        actual = {x.strip() for x in axioms.split(",") if x.strip()}
        assert actual <= allowed, (name, actual - allowed)
    names = [name for name, _ in entries] + empty
    assert len(names) == len(set(names)), "Repeated declaration audits"
    required_new_results = {
        "ReflectedEntropy.SchattenHolder.trace_pairing_le_schatten",
        "ReflectedEntropy.SchattenTriangle.schatten_add_le",
        "ReflectedEntropy.SchattenTriangle.abs_schatten_sub_le_frobenius",
        "ReflectedEntropy.TensorNetworkWick.gaussianGramWord_wick",
        "ReflectedEntropy.TensorContractions.boundaryReplicaObservable_flat_wick",
        "ReflectedEntropy.EntropyContinuity.entropy_continuity_log",
        "ReflectedEntropy.EntropyContinuity.entropy_difference_tendsto_mean_absolute_error",
        "ReflectedEntropy.GramTraceDistance.gram_traceNorm_sub_le",
        "ReflectedEntropy.GaussianSmallBall.gaussian_banach_monomial_carberyWright",
        "ReflectedEntropy.GaussianPolynomialNull.gaussian_polynomial_zeroSet",
        "ReflectedEntropy.GaussianPolynomialTopSmallBall.gaussian_uniformSmallBall",
        "ReflectedEntropy.GaussianPolynomialSmallBall.gaussian_uniformMeanSmallBall",
        "ReflectedEntropy.GaussianPolynomialSmallBall.gaussian_varying_dimension_mean_sublevel_tendsto_zero",
        "ReflectedEntropy.GaussianPolynomialSmallBall.gaussian_polynomial_witness_logarithmic_exponent",
        "ReflectedEntropy.GaussianMultilinearFin.gaussian_multilinear_scaled_smallBall",
        "ReflectedEntropy.GaussianHermiteTensor.truncate_error_squared_norm_top",
        "ReflectedEntropy.GaussianHaar.gaussian_haar_map",
        "ReflectedEntropy.GaussianHaar.haarVector_unitary_map",
        "ReflectedEntropy.GaussianHaarTensor.contracted_density_law",
        "ReflectedEntropy.HaarReflectedEntropy.reflected_entropy_law",
        "ReflectedEntropy.HaarReflectedEntropy.reflected_entropy_mean_error_eq",
        "ReflectedEntropy.PurificationTaylor.scalarPolynomial_error_bound",
        "ReflectedEntropy.MatrixPurificationApprox.purification_polynomial_error",
        "ReflectedEntropy.MatrixCFCMeasurable.measurable_purification_power",
        "ReflectedEntropy.PhysicalMatrixEntropy.renyi_eq_schatten_normalization",
        "ReflectedEntropy.SchattenMeasurable.measurable_singularMoment",
        "ReflectedEntropy.CutGramMoment.normalizedComponent_even_moment_le",
        "ReflectedEntropy.CutGramIdentity.normalizedComponent_empty_eq_one",
        "ReflectedEntropy.GaussianBlockConditional.conditionalAverage_contraction",
        "ReflectedEntropy.CenteredNetworkPhysicalRank.realign_physicalComponent_rank",
        "ReflectedEntropy.CenteredNetworkDualMoment.expected_normalizedCoefficient_dual_bound",
        "ReflectedEntropy.NetworkReplicaTaylorCorrelation.taylor_pairing_tendsto_one",
        "ReflectedEntropy.NetworkReplicaMomentInputs.common_polynomial_pairing_mean_lower",
        "ReflectedEntropy.NetworkReplicaRawPolynomial.eval_common_approximation",
        "ReflectedEntropy.GaussianEffectivePurificationEntropy.actual_entropy_probability_and_mean",
        "ReflectedEntropy.EffectiveCutMeasurable.measurable_effective_factor",
        "ReflectedEntropy.EffectiveCutFlatness.weighted_right_gram_tail_tendsto_zero",
        "ReflectedEntropy.ReflectedEntropyNormalization.physical_reflectedEntropy_eq_of_gram_smul",
        "ReflectedEntropy.PhysicalEffectiveEntropyTransfer.physical_limits_of_effective",
        "ReflectedEntropy.HaarEntropyLimitTransfer.haar_probability_and_mean",
        "ReflectedEntropy.CutGramGroupedEffective.exists_groupedFactor_flat_tail",
        "ReflectedEntropy.CutGramPhysicalEffective.groupedFactor_gram_flat",
        "ReflectedEntropy.PhysicalTaylorComponentIdentity.sum_realign_taylorComponent",
        "ReflectedEntropy.PhysicalTaylorInterpolation.taylor_real_moment_upper",
        "ReflectedEntropy.PhysicalTaylorPrimary.physicalPolynomial_primary_upper",
        "ReflectedEntropy.OrdinaryNetworkEntropy.ordinary_network_entropy_limit",
        "ReflectedEntropy.VonNeumannComparisonAssembly.limits_of_fourth_moment_comparison",
        "ReflectedEntropy.OrdinaryNetworkVonNeumann.ordinary_network_vonNeumann_limit",
        "ReflectedEntropy.CenteredNetworkSingletonMoment.scaledCoefficient_fourth_moment_upper",
        "ReflectedEntropy.NetworkTriwayEnvelope.entropyCoefficient_eq_triwayMinimum",
        "ReflectedEntropy.NetworkTriwayEnvelope.ordinary_network_entropy_limit_triway",
        "ReflectedEntropy.CanonicalNetworkVonNeumann.canonical_network_vonNeumann_limit",
        "ReflectedEntropy.CandidateNetworkEntropy.candidate_network_entropy_limit",
        "ReflectedEntropy.CandidateNetworkMoment.candidate_integer_moment_upper",
        "ReflectedEntropy.CandidateChannelOrthogonality.candidate_crossGram_expectation_zero",
        "ReflectedEntropy.CandidateEffectiveDescription.mixture_trace_distance",
        "ReflectedEntropy.CandidateEffectiveDescription.mean_blocks_error",
        "ReflectedEntropy.CandidateEffectiveDescription.geometric_sector_moment",
        "ReflectedEntropy.CandidateEffectiveDescription.sectorSpectrum_entropy",
        "ReflectedEntropy.CandidateNetworkMixture.candidate_network_mixture_rate",
        "ReflectedEntropy.WedgeMinimum.exists_inner_minimizer",
        "ReflectedEntropy.WedgeFlatness.inside_flat",
        "ReflectedEntropy.WedgeOverlap.uniform_weight",
        "ReflectedEntropy.WedgeRank.gram_rank",
        "ReflectedEntropy.WedgeOverlap.geometric_moment_lower",
        "ReflectedEntropy.WedgeTight.physical_lower",
        "ReflectedEntropy.WedgeTight.network_tight_triway",
        "ReflectedEntropy.WedgeTight.network_tight_vonNeumann",
        "ReflectedEntropy.WedgeEndpoint.joint_network_limit",
        "ReflectedEntropy.WedgeTight.joint_network_tight",
    }
    assert required_new_results <= set(names), required_new_results - set(names)
    sources = sorted(p for p in root.rglob("*.lean") if ".lake" not in p.parts)
    expected_prints = 0
    for path in sources:
        source = path.read_text()
        code = lean_code(source)
        assert not re.search(r"\b(?:sorry|admit|axiom|constant)\b", code), path
        expected_prints += len(re.findall(r"^#print axioms\b", code, re.M))
    assert len(names) == expected_prints, (len(names), expected_prints)
    lakefile = (root / "lakefile.toml").read_text()
    roots_text = re.search(r"roots\s*=\s*\[([^]]+)\]", lakefile, re.S)
    assert roots_text
    configured = set(re.findall(r'"([^"]+)"', roots_text[1]))
    actual = {str(p.relative_to(root).with_suffix("")).replace("/", ".") for p in sources}
    assert configured == actual, (configured - actual, actual - configured)
    imported = set(re.findall(r"^import\s+(\S+)", (root / "ReflectedEntropy.lean").read_text(), re.M))
    expected_imports = actual - {"ReflectedEntropy", "AxiomAudit"}
    assert imported == expected_imports, (imported - expected_imports, expected_imports - imported)
    default_modules = re.search(
        r"  formalization_modules=\(\n(.*?)\n  \)\nfi", (root / "check.sh").read_text(), re.S
    )
    assert default_modules, "Default complete-build module list missing"
    checked_modules = {line.strip().replace("/", ".") for line in default_modules[1].splitlines()
                       if line.strip()}
    assert checked_modules == actual, (checked_modules - actual, actual - checked_modules)
    report = {
        "lean": log.splitlines()[0],
        "mathlib": "v4.19.0",
        "source_modules": len(sources),
        "explicit_result_axiom_audits": len(names),
        "safe_declarations_audited": int(audit[1]),
        "theorems_including_generated": int(audit[2]),
        "allowed_axioms": sorted(allowed),
        "admissions_or_project_axioms": False,
        "source_sha256": {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
                          for p in sources},
        "complete_ordinary_network_entropy_theorem_verified": True,
        "all_published_intermediate_lemmas_verified": False,
        "gaussian_haar_coupling_verified": True,
        "required_specialized_network_identities_verified": True,
        "final_network_integration_verified": True,
        "fixed_real_replica_index_above_one_verified": True,
        "von_neumann_endpoint_verified": True,
        "independent_canonical_two_and_four_copy_proof_verified": True,
        "end_to_end_theorems": [
            "ReflectedEntropy.OrdinaryNetworkEntropy.ordinary_network_entropy_limit",
            "ReflectedEntropy.NetworkTriwayEnvelope.ordinary_network_entropy_limit_triway",
            "ReflectedEntropy.OrdinaryNetworkVonNeumann.ordinary_network_vonNeumann_limit",
            "ReflectedEntropy.CanonicalNetworkVonNeumann.canonical_network_vonNeumann_limit",
            "ReflectedEntropy.CandidateNetworkEntropy.candidate_network_entropy_limit",
            "ReflectedEntropy.CandidateNetworkMixture.candidate_network_mixture_rate",
            "ReflectedEntropy.WedgeOverlap.geometric_moment_lower",
            "ReflectedEntropy.WedgeTight.network_tight_triway",
            "ReflectedEntropy.WedgeTight.network_tight_vonNeumann",
            "ReflectedEntropy.WedgeEndpoint.joint_network_limit",
            "ReflectedEntropy.WedgeTight.joint_network_tight",
        ],
        "candidate_gaussian_entropy_all_fixed_positive_indices_verified": True,
        "candidate_expected_operator_orthogonality_verified": True,
        "candidate_positive_mixture_algebra_and_trace_distance_bound_verified": True,
        "auxiliary_flat_sector_spectrum_identities_verified": True,
        "candidate_mixture_network_mean_big_O_separately_assembled": True,
        "actual_cut_gram_component_moments_verified": True,
        "normalized_empty_half_cut_identity_verified": True,
        "actual_dual_moment_and_taylor_correlation_verified": True,
        "physical_entropy_normalization_verified": True,
        "effective_factor_analytic_transfer_verified": True,
        "candidate_scope": "Actual Gaussian-centered component at any fixed feasible candidate, nonnegative weights, exact flat integer bonds and each fixed finite n>0; probability and mean absolute entropy convergence with no outer minimum or uniqueness assumption. Actual Gaussian channel mixture has a graph-derived mean trace-distance half-gap rate. Averaged cross-Gram orthogonality and auxiliary finite sector-spectrum identities are verified; physical direct-sum supports are not asserted.",
        "requested_dependency_status": {
            "schatten": "Verified rectangular conjugate Holder, triangle/reverse triangle for p>1, and Frobenius approximation comparison for p>=2.",
            "tensor_contractions": "Verified actual Gaussian replica and mixed Gram-word integrals, exact loop counts, and terminal-pinned flat-bond energy partition functions.",
            "entropy_continuity": "Verified actual trace-distance continuity, coefficient/marginal distance bridge, and growing-dimension probability/mean transfer.",
            "gaussian_haar_coupling": "Verified actual finite complex Gaussian normalization equals canonical Lebesgue surface probability, unitary invariance, independent vertex product law, a.e. radial cancellation, and exact normalized density and physical reflected entropy probability/mean laws.",
            "purification_analysis": "Verified arbitrary-order scalar power Taylor polynomials, support-rank Frobenius errors, functional calculus and Schatten measurability, the actual measurable effective cut factor and its Gram/physical normalization identities, and flatness from the original unique outer cut. Genuine polynomial coordinates and moments yield the final physical Gaussian and canonical bulk Haar entropy limits.",
            "specialized_network_inputs": "Verified actual cut-Gram high moments, half-network amplitude identities, whole-block conditional matrix-word sewing, unequal-block Wick estimates, finite Taylor expansion and component summation, real-order primary moments, physical amputated rank, normalized dual Schatten estimates, coefficient-one Taylor correlation and scalar mean lower bound. The endpoint uses an actual centered fourth moment, rank and entropy-continuity transfer.",
            "general_carbery_wright_verified": False,
            "required_scalar_gaussian_small_ball_verified": True,
            "carbery_wright_partial_scope": "Verified the required mean-normalized Gaussian polynomial uniform-vanishing modulus for every fixed degree, uniformly over all finite coordinate counts and coefficients, and its varying-dimension/logarithmic-witness consequences. Proved via actual Gaussian block laws, finite differences, all-degree multilinear estimates, Hermite expansion and truncation. Sharp quantitative Carbery-Wright and general Banach-valued versions are not asserted.",
        },
        "scope": "Fixed finite ordinary graph, disjoint nonempty A/B/C terminals, independent canonical Haar bulk tensors, exact flat integer bond dimensions d_e=chi^w_e, fixed positive weights and a unique AB:C outer minimum cut. For each fixed real m>0 and n>1, the physical reflected Renyi entropy divided by log chi converges in probability and mean absolute error to the finite attained geometric envelope divided by n-1. The separate physical von Neumann endpoint converges to twice the internal A:B minimum in the outer wedge. The Wedge theorems give bounded additive errors in probability at both fixed indices and for n tending to one from the right with fixed m. The sharp geometric lower tail is proved directly on the Gaussian network.",
        "limitations": [
            "No physical main-entropy theorem for arbitrary n<1 or a global holomorphic limiting geometric envelope. The separate Gaussian candidate-vector theorem covers all fixed finite n>0.",
            "No uniform estimate over growing graphs, varying purification powers, or a closing outer-cut gap. The varying-index theorem covers approach to one from above.",
            "Not every published intermediate lemma or Theorem 4's separate reverse-optimization route is reproduced.",
            "Sharp quantitative and general Banach-valued Carbery-Wright theorems are not claimed; the required dimension-uniform scalar conclusion is proved.",
        ],
    }
    (root / "verification_summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: value for key, value in report.items() if key != "source_sha256"}, indent=2))


if __name__ == "__main__":
    main()
