/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module
public import DensityProof

@[expose] public section
namespace Erdos12

theorem erdos_12.variants.erdos_sarkozy_density_0 (A : Set ℕ) (hA : IsGood A) : A.HasDensity 0 := by
  have den (N : ℕ) : (Set.Iio N).ncard = N := by
    simpa [seen] using ncard_seen Set.univ N
  simpa only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter, ncard_seen, den]
    using density_seen A (half_phase_of_good A hA)

#print axioms erdos_12.variants.erdos_sarkozy_density_0

end Erdos12

