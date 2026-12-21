# Spatial coordinates and the upper-bound trial space

The proof constructs trial states in spatial coordinates and compares
their energies with the min–max levels of the momentum fiber. Start with
[the form comparison](../ExcitationUpperBound/Fiber/Comparison.lean) and
[the main theorem](../ExcitationUpperBound/Main.lean).

```lean
import ExcitationUpperBound.Main

#check Spatial.Coordinates.domainFourierAt
#check ExcitationUpperBound.fiberHamiltonianForm_eq_pullback
#check ExcitationUpperBound.minmaxValue_eq_fiberLevel
#check Spatial.spatial_minMax_upper_bound
#check ExcitationUpperBound.excitation_upper_bound
```

## From momentum fibers to spatial coordinates

[`StrongCoupling.Hamiltonian.Fiber`](../StrongCoupling/Hamiltonian/Fiber.lean)
defines the rescaled Hamiltonian by conjugating the signed PolaronLibrary
fiber at momentum $\alpha P$ with the Fock dilation and multiplying the
energy by $\alpha^{-2}$. The [scaling convention](../StrongCoupling/Hamiltonian/Scaling.lean)
uses $g=-\sqrt{\alpha}(2\pi)^{-3/2}$. The theorem `fiberLevel_eq_canonical`
relates the resulting levels to the library's nonnegative coupling $g^2$.

The [shared comparison](../StrongCoupling/Spatial/Coordinates/Comparison.lean)
treats zero momentum. For $\alpha\geq 1$ and arbitrary $P$, the
[Fourier isometry](../ExcitationUpperBound/Fiber/Fourier.lean)
`Spatial.Coordinates.domainFourierAt` identifies the spatial form domain
with the momentum energy domain and preserves the ambient Fock norm.
The [diagonal identity](../ExcitationUpperBound/Fiber/Comparison.lean)
matches the shifted kinetic term, the number term and the interaction.
Polarization gives the full form identity. Transport of trial spaces
then gives `minmaxValue_eq_fiberLevel` at each dimension.

## Reusable spatial theory

Import [`StrongCoupling.Spatial`](../StrongCoupling/Spatial.lean) for the
spatial construction. Many auxiliary results are in `Spatial.Bosons` and
`Spatial.Analysis`.

| Component under `StrongCoupling.Spatial` | Mathematical role |
| --- | --- |
| [Fock](../StrongCoupling/Spatial/Fock) and [Occupation](../StrongCoupling/Spatial/Occupation) | Symmetric sectors, number operators, fields and finite families of modes |
| [Fourier](../StrongCoupling/Spatial/Fourier) | Second quantization, changes of variables, total momentum and number graphs |
| [Interaction](../StrongCoupling/Spatial/Interaction) and [Energy](../StrongCoupling/Spatial/Energy) | Weighted forms, their domains and removal of the ultraviolet cutoff |
| [Coherent](../StrongCoupling/Spatial/Coherent) | Coherent-state moments and resolutions on finite sets of modes |
| [Probability](../StrongCoupling/Spatial/Probability) | Sampling, empirical polynomial kernels and tests for a translation orbit |
| [Coordinates](../StrongCoupling/Spatial/Coordinates) | Transport of the spatial form and its levels to the scaled momentum fiber |

## Constructing the trial space

1. Use the [Bogoliubov occupations](BOGOLIUBOV.md) to choose the finite
   squeezed states. The [physical trial map](../ExcitationUpperBound/Trial/PhysicalTrialMap.lean)
   projects the corrected electron state $F_0-\alpha^{-1}F_1$ to the fiber.
2. The [Gram estimates](../ExcitationUpperBound/Variational/MatchedTrialSpace.lean)
   give control of the norm and preserve the dimension. The spatial theorem
   uses an occupation index $j$ and a trial space of dimension $j+1$.
3. The [energy expansion](../ExcitationUpperBound/Energy/CenteredTrialExpansion.lean)
   splits the numerator into product, mixed and correction terms.
   [Combining their bounds](../ExcitationUpperBound/Energy/CorrectedNumerator.lean)
   supplies the input to the [min–max argument](../ExcitationUpperBound/Variational/MinMax.lean).

The [spatial upper bound](../ExcitationUpperBound/Variational/SpatialUpperBound.lean)
uses $\lVert P\rVert\leq \sqrt{2M}\,\alpha$ in the trial estimates. The
[public theorem](../ExcitationUpperBound/Main.lean) takes the dimension
$n\geq 1$, sets $j=n-1$ and uses the form comparison to eliminate the
auxiliary bases. See the [Pekar guide](CLASSICAL.md) for the mass $M$.

---

Adapted from the [lower-bound project’s spatial guide](https://github.com/PolaronFormalization/Lower-bounds-excitation-spectrum/blob/23984be392082b5866d8786d2ee1237983b26efc/docs/SPATIAL.md) under the [Apache 2.0 license](../LICENSE).
