# Lean proof index for Version 2.0

[Paper](https://doi.org/10.5281/zenodo.25243977) · [Section 10, PDF](paper/postselection.pdf#page=22) · [Release](https://github.com/supergitty520/postselection-and-logical-consequence/releases/tag/v2.0.0) · [Audit log](verification/logs/lean.txt)

All 253 public theorem declarations are linked to the verified [Lean source commit](https://github.com/supergitty520/postselection-and-logical-consequence/tree/8b2743d6143c2753097a9b212c953753d6d33240/lean) at `8b2743d6143c2753097a9b212c953753d6d33240`. The release commit adds the paper and this index without changing the proofs.

Section 10 distinguishes the formal results from the arguments proved on paper. In particular, the results for Theorems 5.1 and 6.4 below concern finite necessity. The geometry results use supplied matrix factors and Born identities. The delay formalization covers two-dimensional algebra.

## Selected results

| Paper | Lean declarations |
|---|---|
| Theorem 3.2, binary classification outside four paths | [`BinaryToAll.binary_iff_all`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/BinaryToAll.lean#L112) |
| Theorem 4.1, sharp four-path bound | [`FourBounds.allSix`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourBounds.lean#L179), [`FourBounds.sharp`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourBounds.lean#L225) |
| Theorem 5.1, finite necessity | [`DualCapacity.graph_capacity_both`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/DualCapacity.lean#L90) |
| Theorem 6.4, finite necessity | [`Sequential.necessary`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L154), [`Sequential.subset_capacities`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L189) |
| Two projections in both orders | [`Sequential.projection_gap`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L320) |
| Equation (17), both formulas | [`FifthPath.binary_max`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FifthPath.lean#L186), [`FifthPath.three_result`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FifthPath.lean#L220) |
| Proposition 8.1, support and recovery | [`FamilySupport.characterize`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FamilySupport.lean#L114), [`FamilySupport.invariant_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FamilySupport.lean#L122) |
| Proposition 8.2, common labels | [`RecordGeometry.common_labels`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RecordGeometry.lean#L57) |
| Corollary 8.3, binary positivity | [`FamilySupport.binary_support_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FamilySupport.lean#L192) |
| Joint span in (20) | [`KernelGeometry.trace_zero_joint`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/KernelGeometry.lean#L290) |
| Proposition 8.4, both kernel tests | [`RecordGeometry.joint_criterion`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RecordGeometry.lean#L71) |
| Conditioning on success | [`RecordGeometry.conditioned_criterion`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RecordGeometry.lean#L149) |
| Equation (21), two-dimensional steps | [`Delay.cayley_hamilton`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Delay.lean#L18), [`Delay.squared_bound`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Delay.lean#L29), [`Delay.common_bound`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Delay.lean#L36) |

## All declarations by module

The historical modules ThreeBoxes, SupportLogic, Translation and BornThree are included to make the audit reproducible. The present nonvacuous definition is in FamilySupport.

### BinaryCore

- [`BinaryCore.rows_and_balance`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/BinaryCore.lean#L31) (line 31)
- [`BinaryCore.rigid`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/BinaryCore.lean#L57) (line 57)

### BinaryToAll

- [`BinaryToAll.derive_checks`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/BinaryToAll.lean#L74) (line 74)
- [`BinaryToAll.binary_iff_all`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/BinaryToAll.lean#L112) (line 112)

### BornFour

- [`BornFour.modulus`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/BornFour.lean#L23) (line 23)
- [`BornFour.expand`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/BornFour.lean#L48) (line 48)
- [`BornFour.block`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/BornFour.lean#L62) (line 62)
- [`BornFour.every_binary`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/BornFour.lean#L68) (line 68)
- [`BornFour.three`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/BornFour.lean#L80) (line 80)
- [`BornFour.gram_family`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/BornFour.lean#L93) (line 93)
- [`BornFour.observed_rates`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/BornFour.lean#L107) (line 107)

### BornThree

- [`BornThree.expand`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/BornThree.lean#L35) (line 35)
- [`BornThree.data`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/BornThree.lean#L40) (line 40)
- [`BornThree.posteriors`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/BornThree.lean#L57) (line 57)
- [`BornThree.budget_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/BornThree.lean#L70) (line 70)
- [`BornThree.common_iff_zero`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/BornThree.lean#L77) (line 77)
- [`BornThree.separation`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/BornThree.lean#L87) (line 87)
- [`BornThree.example_three_quarters`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/BornThree.lean#L103) (line 103)

### Delay

- [`Delay.cayley_hamilton`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Delay.lean#L18) (line 18)
- [`Delay.squared_bound`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Delay.lean#L29) (line 29)
- [`Delay.common_bound`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Delay.lean#L36) (line 36)
- [`Delay.interval_test`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Delay.lean#L42) (line 42)
- [`Delay.contrast_error`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Delay.lean#L47) (line 47)
- [`Delay.rotation`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Delay.lean#L53) (line 53)
- [`Delay.sharp_modulus`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Delay.lean#L69) (line 69)
- [`Delay.norm_interval_test`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Delay.lean#L84) (line 84)
- [`Delay.clipped_lower`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Delay.lean#L95) (line 95)

### DualCapacity

- [`DualCapacity.cap_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/DualCapacity.lean#L42) (line 42)
- [`DualCapacity.complementary_row`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/DualCapacity.lean#L46) (line 46)
- [`DualCapacity.complementary_budget`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/DualCapacity.lean#L70) (line 70)
- [`DualCapacity.graph_capacity_both`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/DualCapacity.lean#L90) (line 90)
- [`DualCapacity.admissible`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/DualCapacity.lean#L119) (line 119)
- [`DualCapacity.mass_radius`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/DualCapacity.lean#L125) (line 125)
- [`DualCapacity.initial_valid`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/DualCapacity.lean#L137) (line 137)
- [`DualCapacity.response_bounds`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/DualCapacity.lean#L155) (line 155)
- [`DualCapacity.signed_output`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/DualCapacity.lean#L165) (line 165)
- [`DualCapacity.component`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/DualCapacity.lean#L172) (line 172)
- [`DualCapacity.zero_capacity`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/DualCapacity.lean#L187) (line 187)
- [`DualCapacity.sizes`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/DualCapacity.lean#L202) (line 202)
- [`DualCapacity.combine_row`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/DualCapacity.lean#L234) (line 234)
- [`DualCapacity.zero_capacity_row`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/DualCapacity.lean#L254) (line 254)
- [`DualCapacity.nonuniform_example`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/DualCapacity.lean#L289) (line 289)

### FamilySupport

- [`FamilySupport.restrict_eq`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FamilySupport.lean#L25) (line 25)
- [`FamilySupport.restrict_onto`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FamilySupport.lean#L34) (line 34)
- [`FamilySupport.restrict_operations`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FamilySupport.lean#L41) (line 41)
- [`FamilySupport.pullback`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FamilySupport.lean#L50) (line 50)
- [`FamilySupport.recover`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FamilySupport.lean#L61) (line 61)
- [`FamilySupport.family_zero`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FamilySupport.lean#L81) (line 81)
- [`FamilySupport.family_positive`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FamilySupport.lean#L95) (line 95)
- [`FamilySupport.characterize`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FamilySupport.lean#L114) (line 114)
- [`FamilySupport.invariant_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FamilySupport.lean#L122) (line 122)
- [`FamilySupport.matched_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FamilySupport.lean#L129) (line 129)
- [`FamilySupport.binary_weight_pos`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FamilySupport.lean#L146) (line 146)
- [`FamilySupport.binary_error_transfer`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FamilySupport.lean#L154) (line 154)
- [`FamilySupport.binary_exact_transfer`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FamilySupport.lean#L176) (line 176)
- [`FamilySupport.binary_support_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FamilySupport.lean#L192) (line 192)
- [`FamilySupport.nonvacuity_example`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FamilySupport.lean#L225) (line 225)

### FifthPath

- [`FifthPath.expansion`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FifthPath.lean#L33) (line 33)
- [`FifthPath.gram`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FifthPath.lean#L41) (line 41)
- [`FifthPath.both_outcomes`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FifthPath.lean#L56) (line 56)
- [`FifthPath.classify`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FifthPath.lean#L131) (line 131)
- [`FifthPath.compare_branches`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FifthPath.lean#L175) (line 175)
- [`FifthPath.binary_max`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FifthPath.lean#L186) (line 186)
- [`FifthPath.counterexample`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FifthPath.lean#L201) (line 201)
- [`FifthPath.three_result`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FifthPath.lean#L220) (line 220)
- [`FifthPath.stability_gap`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FifthPath.lean#L250) (line 250)

### FourBounds

- [`FourBounds.eliminate`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourBounds.lean#L42) (line 42)
- [`FourBounds.paired`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourBounds.lean#L61) (line 61)
- [`FourBounds.gramBounds`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourBounds.lean#L70) (line 70)
- [`FourBounds.scaledTV`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourBounds.lean#L108) (line 108)
- [`FourBounds.tvBound`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourBounds.lean#L134) (line 134)
- [`FourBounds.fourBound`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourBounds.lean#L145) (line 145)
- [`FourBounds.witnessGram`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourBounds.lean#L154) (line 154)
- [`FourBounds.witnessBinary`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourBounds.lean#L164) (line 164)
- [`FourBounds.witnessTV`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourBounds.lean#L169) (line 169)
- [`FourBounds.allSix`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourBounds.lean#L179) (line 179)
- [`FourBounds.converse`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourBounds.lean#L207) (line 207)
- [`FourBounds.sharp`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourBounds.lean#L225) (line 225)

### FourPaths

- [`FourPaths.normSq_nonneg`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourPaths.lean#L22) (line 22)
- [`FourPaths.rates`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourPaths.lean#L39) (line 39)
- [`FourPaths.witness_formula`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourPaths.lean#L44) (line 44)
- [`FourPaths.threshold`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourPaths.lean#L50) (line 50)
- [`FourPaths.positive_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourPaths.lean#L54) (line 54)
- [`FourPaths.all_binary`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourPaths.lean#L58) (line 58)
- [`FourPaths.selected_probability`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourPaths.lean#L65) (line 65)
- [`FourPaths.compare_three`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourPaths.lean#L74) (line 74)
- [`FourPaths.endpoints`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourPaths.lean#L93) (line 93)
- [`FourPaths.rate_error`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourPaths.lean#L102) (line 102)
- [`FourPaths.exact_gap`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/FourPaths.lean#L109) (line 109)

### HiddenModel

- [`HiddenModel.half_of_mixture`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L35) (line 35)
- [`HiddenModel.local_identity`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L39) (line 39)
- [`HiddenModel.remainder`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L50) (line 50)
- [`HiddenModel.triangle`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L57) (line 57)
- [`HiddenModel.mag_nonneg`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L92) (line 92)
- [`HiddenModel.mag_add`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L96) (line 96)
- [`HiddenModel.omitted`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L113) (line 113)
- [`HiddenModel.positive_part`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L123) (line 123)
- [`HiddenModel.row_budget`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L141) (line 141)
- [`HiddenModel.amount_without`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L155) (line 155)
- [`HiddenModel.pair_delta`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L179) (line 179)
- [`HiddenModel.amount_add`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L187) (line 187)
- [`HiddenModel.amount_le`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L196) (line 196)
- [`HiddenModel.amount_scale`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L204) (line 204)
- [`HiddenModel.amount_zero`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L212) (line 212)
- [`HiddenModel.amount_mag_sub`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L219) (line 219)
- [`HiddenModel.amount_flip`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L230) (line 230)
- [`HiddenModel.mag_scale`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L249) (line 249)
- [`HiddenModel.combined_budget`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L259) (line 259)
- [`HiddenModel.gap_eq`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L302) (line 302)
- [`HiddenModel.sum_off_diagonal`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L309) (line 309)
- [`HiddenModel.graph_budget`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L331) (line 331)
- [`HiddenModel.graph_capacity`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/HiddenModel.lean#L361) (line 361)

### KernelGeometry

- [`KernelGeometry.compress`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/KernelGeometry.lean#L125) (line 125)
- [`KernelGeometry.trace_gram`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/KernelGeometry.lean#L130) (line 130)
- [`KernelGeometry.trace_squares`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/KernelGeometry.lean#L151) (line 151)
- [`KernelGeometry.trace_zero_product`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/KernelGeometry.lean#L194) (line 194)
- [`KernelGeometry.trace_zero_columns`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/KernelGeometry.lean#L206) (line 206)
- [`KernelGeometry.trace_zero_span`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/KernelGeometry.lean#L231) (line 231)
- [`KernelGeometry.trace_zero_all_columns`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/KernelGeometry.lean#L261) (line 261)
- [`KernelGeometry.trace_zero_span_all`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/KernelGeometry.lean#L275) (line 275)
- [`KernelGeometry.trace_zero_joint`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/KernelGeometry.lean#L290) (line 290)

### ListBudget

- [`ListBudget.sum_constant`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/ListBudget.lean#L13) (line 13)
- [`ListBudget.length_gt_two`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/ListBudget.lean#L27) (line 27)
- [`ListBudget.perm_sum`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/ListBudget.lean#L37) (line 37)
- [`ListBudget.strict_subsum`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/ListBudget.lean#L61) (line 61)
- [`ListBudget.four_lt_one`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/ListBudget.lean#L87) (line 87)

### Partition

- [`Partition.inter_singleton`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Partition.lean#L38) (line 38)
- [`Partition.inter_pair`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Partition.lean#L43) (line 43)
- [`Partition.mass_singleton`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Partition.lean#L51) (line 51)
- [`Partition.mass_pair`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Partition.lean#L56) (line 56)
- [`Partition.mass_perm`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Partition.lean#L61) (line 61)
- [`Partition.mass_append`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Partition.lean#L71) (line 71)
- [`Partition.mass_flatten`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Partition.lean#L81) (line 81)
- [`Partition.total_formula`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Partition.lean#L89) (line 89)
- [`Partition.zero_compatible`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Partition.lean#L112) (line 112)
- [`Partition.valid_merge`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Partition.lean#L136) (line 136)
- [`Partition.compatible_pairTests`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Partition.lean#L152) (line 152)
- [`Partition.total_merge`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Partition.lean#L156) (line 156)
- [`Partition.recover`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Partition.lean#L169) (line 169)
- [`Partition.pairTests_zero`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Partition.lean#L184) (line 184)
- [`Partition.compatible_iff_zero`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Partition.lean#L208) (line 208)
- [`Partition.compatible_iff_pairTests`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Partition.lean#L216) (line 216)
- [`Partition.cross_sum`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Partition.lean#L232) (line 232)
- [`Partition.total_pos_of_Cauchy`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Partition.lean#L273) (line 273)
- [`Partition.total_pos_of_span`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Partition.lean#L296) (line 296)

### RateCriterion

- [`RateCriterion.opposite`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RateCriterion.lean#L28) (line 28)
- [`RateCriterion.matching_rates`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RateCriterion.lean#L45) (line 45)
- [`RateCriterion.rate_identity`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RateCriterion.lean#L80) (line 80)
- [`RateCriterion.demand`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RateCriterion.lean#L95) (line 95)
- [`RateCriterion.gram_pairs`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RateCriterion.lean#L114) (line 114)
- [`RateCriterion.gram_floor`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RateCriterion.lean#L131) (line 131)
- [`RateCriterion.triangles_iff_ceiling`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RateCriterion.lean#L139) (line 139)
- [`RateCriterion.triangles_iff_peak`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RateCriterion.lean#L145) (line 145)
- [`RateCriterion.capacity_formula`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RateCriterion.lean#L155) (line 155)
- [`RateCriterion.singles_criterion`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RateCriterion.lean#L170) (line 170)
- [`RateCriterion.singles_small_max`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RateCriterion.lean#L181) (line 181)
- [`RateCriterion.binary_criterion`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RateCriterion.lean#L206) (line 206)
- [`RateCriterion.nonuniform`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RateCriterion.lean#L220) (line 220)
- [`RateCriterion.budget_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RateCriterion.lean#L286) (line 286)
- [`RateCriterion.budget_minimum`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RateCriterion.lean#L297) (line 297)
- [`RateCriterion.binary_eighth`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RateCriterion.lean#L303) (line 303)
- [`RateCriterion.example_gram`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RateCriterion.lean#L325) (line 325)
- [`RateCriterion.positive_examples`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RateCriterion.lean#L333) (line 333)
- [`RateCriterion.same_rates`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RateCriterion.lean#L373) (line 373)
- [`RateCriterion.signed_allocation`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RateCriterion.lean#L439) (line 439)

### RecordGeometry

- [`RecordGeometry.excluded_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RecordGeometry.lean#L35) (line 35)
- [`RecordGeometry.implication_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RecordGeometry.lean#L46) (line 46)
- [`RecordGeometry.common_labels`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RecordGeometry.lean#L57) (line 57)
- [`RecordGeometry.joint_criterion`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RecordGeometry.lean#L71) (line 71)
- [`RecordGeometry.positive_normalization`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RecordGeometry.lean#L88) (line 88)
- [`RecordGeometry.conditioned_mass`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RecordGeometry.lean#L118) (line 118)
- [`RecordGeometry.conditioned_valid`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RecordGeometry.lean#L136) (line 136)
- [`RecordGeometry.conditioned_criterion`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/RecordGeometry.lean#L149) (line 149)

### ResponseTest

- [`ResponseTest.necessary`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/ResponseTest.lean#L23) (line 23)
- [`ResponseTest.table_rates`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/ResponseTest.lean#L74) (line 74)
- [`ResponseTest.sufficient`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/ResponseTest.lean#L85) (line 85)
- [`ResponseTest.fits_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/ResponseTest.lean#L100) (line 100)
- [`ResponseTest.binary_pass_but_no_fit`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/ResponseTest.lean#L103) (line 103)

### Rigidity

- [`Rigidity.exists_disjoint_edges`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Rigidity.lean#L63) (line 63)
- [`Rigidity.rigid`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Rigidity.lean#L92) (line 92)

### Schur

- [`Schur.nonnegative`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Schur.lean#L37) (line 37)
- [`Schur.mass`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Schur.lean#L50) (line 50)
- [`Schur.substochastic`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Schur.lean#L55) (line 55)
- [`Schur.identity`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Schur.lean#L66) (line 66)
- [`Schur.flip`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Schur.lean#L69) (line 69)
- [`Schur.zero`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Schur.lean#L73) (line 73)
- [`Schur.select`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Schur.lean#L77) (line 77)
- [`Schur.compose`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Schur.lean#L81) (line 81)
- [`Schur.linear`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Schur.lean#L86) (line 86)
- [`Schur.allowed_compose`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Schur.lean#L92) (line 92)
- [`Schur.allowed_mix`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Schur.lean#L108) (line 108)
- [`Schur.initial`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Schur.lean#L128) (line 128)
- [`Schur.valid_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Schur.lean#L134) (line 134)
- [`Schur.output_mass`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Schur.lean#L139) (line 139)
- [`Schur.row_formula`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Schur.lean#L150) (line 150)
- [`Schur.row_eq_quantum`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Schur.lean#L160) (line 160)
- [`Schur.implementation`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Schur.lean#L167) (line 167)
- [`Schur.rates`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Schur.lean#L183) (line 183)
- [`Schur.witness`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Schur.lean#L190) (line 190)
- [`Schur.diagonal_reduction`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Schur.lean#L199) (line 199)

### Sequential

- [`Sequential.diagonal`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L40) (line 40)
- [`Sequential.dominates`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L83) (line 83)
- [`Sequential.integrated`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L97) (line 97)
- [`Sequential.probe_bound`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L116) (line 116)
- [`Sequential.necessary`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L154) (line 154)
- [`Sequential.subset_capacities`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L189) (line 189)
- [`Sequential.complement_label`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L212) (line 212)
- [`Sequential.label_product`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L216) (line 216)
- [`Sequential.response_valid`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L224) (line 224)
- [`Sequential.select_positive`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L231) (line 231)
- [`Sequential.select_mass`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L238) (line 238)
- [`Sequential.whole`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L243) (line 243)
- [`Sequential.two_block`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L251) (line 251)
- [`Sequential.each_sign_gate`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L271) (line 271)
- [`Sequential.each_sign_sequence`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L276) (line 276)
- [`Sequential.each_single_step`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L286) (line 286)
- [`Sequential.composite_gap`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L290) (line 290)
- [`Sequential.violates_both_tests`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L297) (line 297)
- [`Sequential.no_finite_extension`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L309) (line 309)
- [`Sequential.projection_gap`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L320) (line 320)
- [`Sequential.three_block_gap`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Sequential.lean#L329) (line 329)

### SupportLogic

- [`SupportLogic.mass_test`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/SupportLogic.lean#L19) (line 19)
- [`SupportLogic.full_support`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/SupportLogic.lean#L34) (line 34)
- [`SupportLogic.support_invariance`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/SupportLogic.lean#L45) (line 45)
- [`SupportLogic.regrouping`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/SupportLogic.lean#L63) (line 63)
- [`SupportLogic.hit_positive`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/SupportLogic.lean#L88) (line 88)
- [`SupportLogic.miss_positive`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/SupportLogic.lean#L93) (line 93)
- [`SupportLogic.common_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/SupportLogic.lean#L100) (line 100)
- [`SupportLogic.before_endpoint`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/SupportLogic.lean#L114) (line 114)
- [`SupportLogic.box_groups`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/SupportLogic.lean#L127) (line 127)
- [`SupportLogic.binary_full`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/SupportLogic.lean#L134) (line 134)
- [`SupportLogic.miss_zero_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/SupportLogic.lean#L141) (line 141)
- [`SupportLogic.before_same_logic`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/SupportLogic.lean#L153) (line 153)
- [`SupportLogic.no_table_same_logic`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/SupportLogic.lean#L165) (line 165)
- [`SupportLogic.endpoint`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/SupportLogic.lean#L174) (line 174)
- [`SupportLogic.four_path_example`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/SupportLogic.lean#L204) (line 204)

### ThreeBoxes

- [`ThreeBoxes.lower_bound`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/ThreeBoxes.lean#L76) (line 76)
- [`ThreeBoxes.realize`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/ThreeBoxes.lean#L89) (line 89)
- [`ThreeBoxes.three_box_formula`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/ThreeBoxes.lean#L114) (line 114)
- [`ThreeBoxes.transport_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/ThreeBoxes.lean#L160) (line 160)
- [`ThreeBoxes.transport_minimum`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/ThreeBoxes.lean#L175) (line 175)
- [`ThreeBoxes.equal_rate`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/ThreeBoxes.lean#L183) (line 183)
- [`ThreeBoxes.white_noise_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/ThreeBoxes.lean#L193) (line 193)
- [`ThreeBoxes.ideal_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/ThreeBoxes.lean#L205) (line 205)
- [`ThreeBoxes.one_eighth_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/ThreeBoxes.lean#L215) (line 215)
- [`ThreeBoxes.zero_flip_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/ThreeBoxes.lean#L225) (line 225)

### Translation

- [`Translation.counterexample_criterion`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Translation.lean#L21) (line 21)
- [`Translation.singleton_probe`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Translation.lean#L36) (line 36)
- [`Translation.probes_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Translation.lean#L42) (line 42)
- [`Translation.preserves_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Translation.lean#L51) (line 51)
- [`Translation.enough_to_test_singletons`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Translation.lean#L70) (line 70)
- [`Translation.compose`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Translation.lean#L78) (line 78)
- [`Translation.fixed_labels_iff`](https://github.com/supergitty520/postselection-and-logical-consequence/blob/8b2743d6143c2753097a9b212c953753d6d33240/lean/Translation.lean#L88) (line 88)
